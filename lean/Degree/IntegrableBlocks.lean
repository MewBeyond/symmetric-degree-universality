import Degree.RandomBlock

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Real Random
namespace Arena

variable {A : Arena} {E : Curve} {α : ℝ}

theorem random_norm_sum (Γ : A.Rims α) (h : MassInv E) (hs : 3/4 < Γ.σ)
    (J : Finset Line) (e : ℕ) :
    Summable fun k => ∫ z, ‖A.randomBlock E J e k z‖ ∂law := by
  obtain ⟨τ,ht,hτ⟩ := exists_between hs
  let f := fun p => (2 * bodyCost E τ p)^2
  have hf : Summable f := by
    unfold f
    simp_rw [mul_pow]
    exact (body_square h ht).mul_left _
  let D := Γ.fee J * ∑' p, f p
  have hd : 0 ≤ D := mul_nonneg Γ.fee_pos.le (tsum_nonneg fun _ => sq_nonneg _)
  have hm : Summable fun k => dy k (τ-Γ.σ) := by
    simpa using dy_summable (sub_neg.mpr hτ) 0
  refine Summable.of_norm_bounded (hm.mul_left (√D)) (fun k => ?_)
  have hn := dy_pos k (τ-Γ.σ)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow,sq_sqrt hd]
  refine (cs (A.block_cont E J e k).norm).trans ((random_square Γ E J e k).trans ?_)
  unfold D
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ Γ.fee_pos.le
  calc
    _ ≤ ∑ p ∈ ordBlock E k, f p * dy k (τ-Γ.σ)^2 := by
      refine sum_le_sum fun p hp => ?_
      have := body_nn E Γ.σ p
      refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (block_gain hτ E hp) zero_le_two) 2).trans_eq ?_
      unfold f
      ring
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (hf.sum_le_tsum _ (fun _ _ => sq_nonneg _)) (sq_nonneg _)

end Arena

end Degree
