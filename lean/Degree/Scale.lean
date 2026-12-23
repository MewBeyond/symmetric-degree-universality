import Degree.Character
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-! Dyadic bookkeeping. -/
open Real

def dy (k : ℕ) (a : ℝ) : ℝ := (2:ℝ)^(a*k)

def logCost (k : ℕ) : ℝ := k+1

lemma lc_ge (k : ℕ) : 1 ≤ logCost k := by unfold logCost; simp

lemma lc_pos (k : ℕ) : 0 < logCost k := lt_of_lt_of_le one_pos (lc_ge k)

lemma dy_pos (k : ℕ) (a : ℝ) : 0 < dy k a := by unfold dy; positivity

lemma dy_ne (k : ℕ) (a : ℝ) : dy k a ≠ 0 := (dy_pos k a).ne'

@[simp] lemma dy_zero (k : ℕ) : dy k 0 = 1 := by simp [dy]

lemma dy_one (k : ℕ) : dy k 1 = 2^k := by simp [dy]

lemma dy_scale (k : ℕ) (a : ℝ) : dy k a = (dy k 1)^a := by
  rw [dy_one,dy,mul_comm, Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]

lemma dy_geom (k : ℕ) (a : ℝ) : dy k a = ((2:ℝ)^a)^k :=
  Real.rpow_mul_natCast (by norm_num) _ _

lemma dy_mono (k : ℕ) {a b : ℝ} (h : a ≤ b) : dy k a ≤ dy k b :=
  rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right h (by positivity))

lemma dy_ge (k : ℕ) {a : ℝ} (h : 0 ≤ a) : 1 ≤ dy k a :=
  (dy_zero k).symm.le.trans (dy_mono k h)

lemma dy_mul (k : ℕ) (a b : ℝ) : dy k a * dy k b = dy k (a+b) := by
  unfold dy
  rw [add_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]

lemma dy_pow (k : ℕ) (a : ℝ) (j : ℕ) : dy k a ^ j = dy k (a*j) := by
  unfold dy
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  ring_nf

lemma dy_div (k : ℕ) (a b : ℝ) : dy k a / dy k b = dy k (a-b) := by
  unfold dy
  rw [sub_mul,Real.rpow_sub (by norm_num : (0:ℝ)<2)]

lemma dy_inv (k : ℕ) (a : ℝ) : (dy k a)⁻¹ = dy k (-a) := by
  rw [← one_div, ← dy_zero k,dy_div,zero_sub]

lemma dy_sqrt (k : ℕ) : √(dy k 1) = dy k (1/2) := by
  rw [sqrt_eq_rpow,← dy_scale]

lemma dy_log (k : ℕ) (a : ℝ) : log (dy k a) = a*k*log 2 :=
  log_rpow (by norm_num) _

lemma dy_summable {a : ℝ} (ha : a < 0) (b : ℕ) :
    Summable (fun k : ℕ => logCost k ^ b * dy k a) := by
  have h : ‖(2:ℝ)^a‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2:ℝ)^a)]
    exact (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) ha).trans_eq (rpow_zero _)
  have ht := (summable_pow_mul_geometric_of_norm_lt_one b h).comp_injective
    (show Function.Injective (fun j : ℕ => j+1) from Nat.succ_injective)
  refine (ht.mul_right ((2:ℝ)^a)⁻¹).congr fun k => ?_
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ,dy_geom,logCost]
  have hv : (2:ℝ)^a ≠ 0 := by positivity
  field_simp

lemma dy_bounded {a b : ℝ} (ha : a < b) (c : ℕ) :
    ∃ D > (0:ℝ), ∀ k : ℕ, logCost k ^ c * dy k a ≤ D * dy k b := by
  let S := fun k => logCost k ^ c * dy k (a-b)
  have h0 (k : ℕ) : 0 ≤ S k := mul_nonneg (pow_nonneg (lc_pos k).le _) (dy_pos _ _).le
  have hS : Summable S := dy_summable (sub_neg.mpr ha) c
  refine ⟨(∑' k, S k)+1,add_pos_of_nonneg_of_pos (tsum_nonneg h0) one_pos,fun k => ?_⟩
  rw [← div_le_iff₀ (dy_pos k b), mul_div_assoc,dy_div]
  exact (hS.le_tsum k (fun i _ => h0 i)).trans (le_add_of_nonneg_right zero_le_one)

end Degree
