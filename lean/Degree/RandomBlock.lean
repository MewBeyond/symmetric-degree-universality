import Degree.ProductLaw
import Degree.BandScore

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Real Random

namespace Arena

variable {A : Arena} {J : Finset Line} {E : Curve}
  {α σ τ : ℝ} {k : ℕ}

/-- A smooth block in the product probability space. -/
def randomBlock (A : Arena) (E : Curve) (J : Finset Line) (e k : ℕ) (z : Dials) :=
  ∑ p ∈ ordBlock E k, weight k p • A.beam E J e p (z p)

lemma block_cont (A : Arena) (E : Curve) (J : Finset Line) (e k : ℕ) :
    Continuous (A.randomBlock E J e k) :=
  continuous_finset_sum _ fun p _ =>
    continuous_const.smul ((A.beam_cont E J e p).comp (continuous_apply _))

lemma random_square (Γ : A.Rims α) (E : Curve) (J : Finset Line) (e k : ℕ) :
    (∫ z, ‖A.randomBlock E J e k z‖^2 ∂law) ≤
      Γ.fee J * ∑ p ∈ ordBlock E k, (2 * bodyCost E Γ.σ p)^2 := by
  let P := ordBlock E k
  let μ := uniformMesh P J
  refine mesh_bound ((A.block_cont E J e k).norm.pow 2) (Law.total μ)
    (fun x => scatter P x) (fun z => ?_)
  let f (p : P) (i : Fin (gridSize J)) (j : J) := weight k p *
    phase j.val e (E.θ p) (mesh (gridSize J) i.val * z p)
  have hp : ∀ p ∈ P, E.Ord p := fun _ h => (mem_filter.mp h).2
  have hc (p : P) (i : Fin (gridSize J)) (j : J) :
      |f p i j| ≤ 2 * |sin (E.θ p)|⁻¹ := by
    unfold f
    rw [abs_mul,abs_of_nonneg (weight_nonneg _ _)]
    exact mul_le_mul ((weight_le _ _).trans one_le_two)
      (phase_bound _ _ (hp _ p.property).1.sine.ne' _) (abs_nonneg _) zero_le_two
  have he := Γ.packet_cost hp μ f (fun p j => centered_mesh j _ _ _ _) hc
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun x _ => ?_
  have hw : A.randomBlock E J e k (scatter P x * z) =
      ∑ p : P, (fun j => f p (x p) j • A.basisWave p.val : A.Vectors J) := by
    rw [randomBlock,← sum_coe_sort P]
    refine sum_congr rfl fun p _ => ?_
    funext j
    simp only [beam,Pi.mul_apply,scatter,patch_on,Pi.smul_apply,smul_smul,f]
  dsimp only
  rw [hw]

lemma block_gain (ht : τ < σ) (E : Curve) {p : ℕ} (hp : p ∈ ordBlock E k) :
    bodyCost E σ p ≤ dy k (τ-σ) * bodyCost E τ p := by
  obtain ⟨hb,h⟩ := mem_filter.mp hp
  rw [bodyCost,bodyCost,if_pos h,if_pos h,mul_left_comm (dy _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := tile_bound hb (sub_pos.mpr ht).le
  rw [neg_sub] at he
  rw [show -σ = (τ-σ) + -τ by ring, rpow_add h.1.pp]
  exact mul_le_mul_of_nonneg_right he (by positivity)

end Arena

end Degree
