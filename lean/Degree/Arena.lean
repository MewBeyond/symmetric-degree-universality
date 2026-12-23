import Degree.Sweep
import Degree.SegmentTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Signed times. Nonreal boundary data will be doubled by reflection. -/
structure Arena where
  K : Panel
  times : Finset ℝ
  stable : ∀ t ∈ times, -t ∈ times
  order : ℕ

lemma iter_analytic {g : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ g z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n g) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

namespace Arena

abbrev Tag (A : Arena) := ↥A.times × Fin (A.order+1)

abbrev Jets (A : Arena) := A.Tag → ℂ

abbrev Space (A : Arena) := A.K.Screen × A.Jets

abbrev Obs (A : Arena) := A.Space →L[ℂ] ℂ

def visible (A : Arena) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f A.K.body ∧ ∀ t ∈ A.times, AnalyticAt ℂ f (slot t)

def region (A : Arena) : Set ℂ :=
  A.K.body ∪ slot '' (A.times : Set ℝ)

def jets (A : Arena) (f : ℂ → ℂ) : A.Jets :=
  fun x => iteratedDeriv x.2.val f (slot x.1.val)

def read (A : Arena) (g : ℂ → ℂ) : A.Space := (A.K.view g,A.jets g)

def legal (A : Arena) (v : A.Space) :=
  ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g A.K.body ∧ A.K.view g = v.1

variable {A : Arena} {g f : ℂ → ℂ}

lemma compact (A : Arena) : IsCompact A.region :=
  A.K.compact.union ((A.times.finite_toSet.image slot).isCompact)

lemma inside {a : ℝ} (ha : a < A.K.lo) : A.region ⊆ half a := by
  rintro z (h|⟨t,_,rfl⟩)
  · exact ha.trans_le h.1.1
  · show a < (slot t).re
    rw [slot_re]
    exact ha.trans (A.K.width.trans A.K.high)

lemma visible_iff : A.visible f ↔ AnalyticOnNhd ℂ f A.region := by
  constructor
  · rintro ⟨h,t⟩ z (hz|⟨x,hx,rfl⟩)
    · exact h _ hz
    · exact t x hx
  · exact fun h => ⟨fun _ hz => h _ (Or.inl hz),fun _ ht => h _ (Or.inr ⟨_,ht,rfl⟩)⟩

lemma seen {a : ℝ} (ha : a < A.K.lo) (h : DifferentiableOn ℂ f (half a)) :
    A.visible f := visible_iff.mpr ((h.analyticOnNhd (open_half _)).mono (inside ha))

lemma all_seen (A : Arena) (h : Differentiable ℂ f) : A.visible f :=
  visible_iff.mpr fun z _ => h.analyticAt z

lemma visible.add (hf : A.visible f) (hg : A.visible g) : A.visible (fun z => f z+g z) :=
  visible_iff.mpr fun z hz =>
    (visible_iff.mp hf z hz).add (visible_iff.mp hg z hz)

lemma visible.sub (hf : A.visible f) (hg : A.visible g) : A.visible (fun z => f z-g z) :=
  visible_iff.mpr fun z hz =>
    (visible_iff.mp hf z hz).sub (visible_iff.mp hg z hz)

lemma visible.mul (hf : A.visible f) (c : ℂ) : A.visible (fun z => c*f z) :=
  visible_iff.mpr fun z hz => analyticAt_const.mul (visible_iff.mp hf z hz)

lemma visible.sum {ι : Type} {u : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ u, A.visible (F i)) : A.visible (fun z => ∑ i ∈ u, F i z) :=
  visible_iff.mpr fun z hz => analytic_sum (fun i hi => visible_iff.mp (h i hi) z hz)

end Arena

end Degree
