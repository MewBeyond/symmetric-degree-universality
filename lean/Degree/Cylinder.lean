import Degree.Weyl
import Degree.Budget

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

abbrev Dials := ℕ → Circle

/-- Continuous dependence on a specified finite list of coordinates only. -/
structure Depends {V : Type} [TopologicalSpace V] (P : Finset ℕ) (f : Dials → V) : Prop where
  cont : Continuous f
  same : ∀ x y, (∀ p ∈ P, x p = y p) → f x = f y

namespace Depends

variable {P Q : Finset ℕ} {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
  {f : Dials → V} {g : Dials → W}

lemma extend (hf : Depends P f) (h : P ⊆ Q) : Depends Q f :=
  ⟨hf.cont,fun x y he => hf.same x y fun _ hp => he _ (h hp)⟩

lemma map {φ : V → W} (hf : Depends P f) (h : Continuous φ) :
    Depends P (fun x => φ (f x)) :=
  ⟨h.comp hf.cont,fun x y he => congrArg _ (hf.same x y he)⟩

lemma pair (hf : Depends P f) (hg : Depends Q g) :
    Depends (P ∪ Q) (fun x => (f x,g x)) :=
  ⟨hf.cont.prodMk hg.cont, fun x y he =>
    Prod.ext (hf.same x y fun _ h => he _ (mem_union_left _ h))
      (hg.same x y fun _ h => he _ (mem_union_right _ h))⟩

lemma sample {p : ℕ} (hp : p ∈ P) : Depends P (fun z => z p) :=
  ⟨continuous_apply _,fun _ _ he => he _ hp⟩

def restrictTo (P : Finset ℕ) (f : Dials → V) (x : Rotation.Board P) :=
  f (patch P x 1)

lemma continuous_restrict (hf : Depends P f) : Continuous (restrictTo P f) := by
  apply hf.cont.comp
  refine continuous_pi fun p => ?_
  by_cases hp : p ∈ P
  · simp only [patch,dif_pos hp]
    exact continuous_apply _
  · simp only [patch,dif_neg hp]
    exact continuous_const

lemma restrict_eq (hf : Depends P f) (x : Dials) :
    restrictTo P f (fun p => x p.val) = f x := by
  apply hf.same
  intro p hp
  simp [patch,hp]

end Depends

def visits (E : Curve) (H : ℕ) (z : Dials) (f : Dials → ℝ) :=
  ∑ i ∈ range H, f (spin E ^ i * z)

namespace Depends
variable {P : Finset ℕ} {E : Curve} {f : Dials → ℝ} {δ : ℝ}

lemma restrict_count (hf : Depends P f) (E : Curve) (H : ℕ) (z : Dials) :
    Rotation.count (fun p : P => spin E p) (restrictTo P f) H (fun p => z p) =
      visits E H z f := by
  refine sum_congr rfl fun i _ => ?_
  simpa only [Pi.mul_apply,Pi.pow_apply] using hf.restrict_eq (spin E ^ i * z)

lemma stable (hf : Depends P f) (hp : ∀ p ∈ P, E.Ord p) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ x y, |visits E H x f - visits E H y f| ≤ H * δ := by
  have h := Rotation.independent (p:=fun i : P => i.val) Subtype.val_injective
    (fun i => hp _ i.property)
  filter_upwards [Rotation.translated_count h hf.continuous_restrict hd] with H hh
  intro x y
  rw [← hf.restrict_count,← hf.restrict_count]
  exact hh _ _

theorem positive (hf : Depends P f) (hp : ∀ p ∈ P, E.Ord p)
    (hn : ∀ z, 0 ≤ f z) {x : Dials} (hx : 0 < f x) :
    ∃ η > (0:ℝ), ∀ᶠ H : ℕ in atTop, ∀ z, H * η ≤ visits E H z f := by
  have h := Rotation.independent (p:=fun i : P => i.val) Subtype.val_injective
    (fun i => hp _ i.property)
  have hb := Rotation.mean_pos hf.continuous_restrict (fun z => hn _)
    ((hf.restrict_eq x).symm ▸ hx : 0 < restrictTo P f (fun p => x p.val))
  refine ⟨_,half_pos hb,?_⟩
  filter_upwards [Rotation.weyl h hf.continuous_restrict (half_pos hb)] with H hh
  intro z
  rw [← hf.restrict_count]
  linarith [(abs_le.mp (hh (fun p => z p.val))).1]

end Depends

end Degree
