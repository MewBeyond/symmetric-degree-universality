import Degree.Markov

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {E : Curve} {A : Arena} {J : Finset Line} {α δ η : ℝ}
  {Γ : A.Rims α} {b : ℕ} {f : Dials → ℝ}

lemma beam_cont (A : Arena) (E : Curve) (J : Finset Line) (e p : ℕ) :
    Continuous (A.beam E J e p) :=
  continuous_pi fun j => (phase_cont j.val e (E.θ p)).smul continuous_const

lemma middle_dep (A : Arena) (E : Curve) (J : Finset Line) (e k a b : ℕ) :
    Depends (band E a b) (A.middle E J e k a b) := by
  refine ⟨continuous_finset_sum _ (fun p _ =>
    continuous_const.smul ((A.beam_cont E J e p).comp (continuous_apply _))),?_⟩
  intro x y he
  exact sum_congr rfl fun p hp => by rw [he p hp]

lemma chosen_dep (A : Arena) (E : Curve) (J : Finset Line) (e a b : ℕ) :
    Depends (band E a b) (A.chosen E J e a b) := by
  refine ⟨continuous_finset_sum _ (fun p _ =>
    (A.beam_cont E J e p).comp (continuous_apply _)),?_⟩
  intro x y he
  exact sum_congr rfl fun p hp => by rw [he p hp]

theorem band_score (hd : 0 < δ) (he : 0 < η) (hf : Depends (band E 0 b) f)
    (hn : ∀ x, 0 ≤ f x)
    (hpos : ∀ᶠ H : ℕ in atTop, ∀ z, H * η ≤ visits E H z f)
    (hs : Γ.small E J (δ^2/2) b) (e k B : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ z,
      H * (η * δ^2/4) ≤ visits E H z (score f (A.middle E J e k b B) δ) := by
  let P := band E b B
  let μ := uniformMesh P J
  refine lift_score (y:=fun x => scatter P x) hd he hf (A.middle_dep E J e k b B)
    ?_ hn hpos (Law.weight_nn μ) (Law.total μ) ?_
    (fun z => (middle_cost hs e k B z).le)
  · intro p hp
    rcases mem_union.mp hp with h|h <;> exact (band_mem.mp h).2
  intro z t
  apply hf.same
  intro p hp
  have hx : p ∉ P := disjoint_left.mp band_disjoint hp
  simp only [Pi.mul_apply,scatter,patch_off _ _ hx,Pi.one_apply,one_mul]

end Arena

end Degree
