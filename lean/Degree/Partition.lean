import Degree.Block
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

/-- Nonnegative smooth partition. The same cumulative function is used
for the finite intermediate band. -/
def cutoff (k p : ℕ) : ℝ := smoothTransition (2 - p/(2:ℝ)^k)

def weight (k p : ℕ) : ℝ := cutoff (k+1) p - cutoff k p

lemma cutoff_one {p k : ℕ} (h : p ≤ 2^k) : cutoff k p = 1 := by
  have h' : (p:ℝ) ≤ 2^k := by exact_mod_cast h
  apply smoothTransition.one_of_one_le
  linarith [(div_le_one (by positivity : (0:ℝ) < 2^k)).mpr h']

lemma cutoff_zero {p k : ℕ} (h : 2*2^k ≤ p) : cutoff k p = 0 := by
  apply smoothTransition.zero_of_nonpos
  apply sub_nonpos.mpr
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast h

lemma cutoff_init {p : ℕ} (hp : 2 ≤ p) : cutoff 0 p = 0 :=
  cutoff_zero (by simpa)

lemma cutoff_nonneg (k p : ℕ) : 0 ≤ cutoff k p := smoothTransition.nonneg _

lemma cutoff_le (k p : ℕ) : cutoff k p ≤ 1 := smoothTransition.le_one _

lemma weight_nonneg (k p : ℕ) : 0 ≤ weight k p := by
  apply sub_nonneg.mpr
  apply smoothTransition.monotone
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma weight_le (k p : ℕ) : weight k p ≤ 1 :=
  sub_le_iff_le_add.mpr ((cutoff_le _ _).trans (le_add_of_nonneg_right (cutoff_nonneg _ _)))

lemma weight_low {k p : ℕ} (hp : p ≤ 2^k) : weight k p = 0 := by
  rw [weight, cutoff_one hp,cutoff_one (hp.trans (Nat.pow_le_pow_right (by decide) (by omega))),
    sub_self]

lemma weight_high {k p : ℕ} (hp : 4*2^k ≤ p) : weight k p = 0 := by
  rw [weight,cutoff_zero (by rw [pow_succ];omega),cutoff_zero (by omega),sub_self]

lemma weight_mem {k p : ℕ} (h : weight k p ≠ 0) : p ∈ block k :=
  mem_Icc.mpr ⟨(lt_of_not_ge (mt weight_low h)).le,(lt_of_not_ge (mt weight_high h)).le⟩

lemma weight_sum (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∑ l ∈ range k, weight l p = cutoff k p := by
  unfold weight
  rw [sum_range_sub (fun i => cutoff i p), cutoff_init hp,sub_zero]

lemma weight_hasSum {p : ℕ} (hp : 2 ≤ p) : HasSum (fun l => weight l p) 1 := by
  have h0 : ∀ l ∉ range p, weight l p = 0 := by
    intro l hl
    exact weight_low (le_trans (Nat.le_of_not_lt (mt mem_range.mpr hl)) (Nat.lt_two_pow_self).le)
  have he : HasSum (fun l => weight l p) (∑ l ∈ range p, weight l p) :=
    hasSum_sum_of_ne_finset_zero h0
  rw [weight_sum p hp,cutoff_one (Nat.lt_two_pow_self (n:=p)).le] at he
  exact he

end Degree
