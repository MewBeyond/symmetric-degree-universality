import Degree.Right

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
variable {E : Curve}

/-- Envelope after two interval averages. -/
def probeCost (E : Curve) (p : ℕ) :=
  bodyCost E 1 p * (2 / log p)^2

lemma probe_nn (E : Curve) (p : ℕ) : 0 ≤ probeCost E p :=
  mul_nonneg (body_nn _ _ _) (sq_nonneg _)

lemma log_saving {k p : ℕ} (hp : 2 ≤ p) (ht : p ∈ block k) :
    2/log p ≤ 4/log 2 / ((k:ℝ)+1) := by
  have h : log 2 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast hp)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [div_div,div_le_div_iff₀ (h2.trans_le h) (by positivity)]
  linarith [(block_log ht).1]

theorem probe_sum (h : MassInv E) : Summable (probeCost E) := by
  obtain ⟨B,hB,hb⟩ := h
  have hs : Summable fun k : ℕ => (4/log 2 / ((k:ℝ)+1))^2 := by
    have ht := (summable_nat_add_iff 1).mpr
      (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    refine (ht.mul_left ((4/log 2)^2)).congr fun k => ?_
    simp [mul_pow,div_eq_mul_inv]
  refine bands_sum (hs.mul_left B) (fun p hp => ?_) (probe_nn E) (fun k => ?_)
  · have hn : ¬ E.Ord p := fun ho => by have := ho.1.large; omega
    simp [probeCost,bodyCost,hn]
  calc
    _ = ∑ p ∈ ordBlock E k, weight k p * |sin (E.θ p)|⁻¹ *
        ((p:ℝ)^(-(1:ℝ)) * (2/log p)^2) := by
      simp [probeCost,bodyCost,mul_assoc,ordBlock,sum_filter,ite_mul]
    _ ≤ (∑ p ∈ ordBlock E k, weight k p * |sin (E.θ p)|⁻¹) *
        (dy k (-1)*(4/log 2/((k:ℝ)+1))^2) := by
      rw [sum_mul]
      apply sum_le_sum
      intro p hp
      obtain ⟨ht,ho⟩ := mem_filter.mp hp
      have := weight_nonneg k p
      have h' := log_natCast_nonneg p
      exact mul_le_mul_of_nonneg_left (mul_le_mul (tile_bound ht zero_le_one)
        (pow_le_pow_left₀ (by positivity) (log_saving ho.1.1.two_le ht) _)
          (sq_nonneg _) (dy_pos _ _).le) (by positivity)
    _ ≤ _ := by
      have := dy_pos k (-1)
      refine (mul_le_mul_of_nonneg_right (hb k) (by positivity)).trans ?_
      rw [← mul_assoc,mul_assoc B,dy_mul,add_neg_cancel,dy_zero,mul_one]

end Degree
