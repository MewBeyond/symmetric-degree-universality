import Degree.Mellin

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
open scoped ContDiff

namespace Scalar

def L : ℝ := log 2

lemma posL : 0 < L := log_pos (by norm_num)

def bump (x : ℝ) :=
  smoothTransition (2-exp x/2) - smoothTransition (2-exp x)

lemma bump_support : Function.support bump ⊆ Set.Icc 0 (2*L) := by
  intro x hx
  change bump x ≠ 0 at hx
  constructor
  · by_contra! h
    have hh := exp_le_one_iff.mpr h.le
    exact hx (by unfold bump;rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith),sub_self])
  · by_contra! h
    have hh : 4 ≤ exp x := by
      have ht := exp_le_exp.mpr h.le
      rw [two_mul,exp_add,L,exp_log (by norm_num : (0:ℝ)<2)] at ht
      linarith
    exact hx (by unfold bump;rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith),sub_self])

/-- On the integer samples with nonzero weight the denominator is already
at least L/2. A flat modification below this value also handles scale zero. -/
def safeLog (x : ℝ) := x + smoothTransition (2-4*x/L)*(L-x)

lemma safe_pos (x : ℝ) : 0 < safeLog x := by
  have hl := posL
  unfold safeLog
  rcases le_total x 0 with h|h
  · rw [smoothTransition.one_of_one_le (by
      have := div_nonpos_of_nonpos_of_nonneg (show 4*x ≤ 0 by linarith) hl.le
      linarith),one_mul]
    linarith
  by_cases hu : L/2 ≤ x
  · rw [smoothTransition.zero_of_nonpos (by
      have := (le_div_iff₀ hl).mpr (show 2*L ≤ 4*x by linarith)
      linarith)]
    linarith
  rcases h.eq_or_lt with he|hp
  · rw [← he]
    simp [hl,smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2)]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg (smoothTransition.nonneg _) (by linarith))

lemma safe_exact {x : ℝ} (hx : L/2 ≤ x) : safeLog x = x := by
  unfold safeLog
  rw [smoothTransition.zero_of_nonpos (by
    have := (le_div_iff₀ posL).mpr (show 2*L ≤ 4*x by linarith)
    linarith),zero_mul,add_zero]

def profile (q x : ℝ) := q*bump x / safeLog ((1-q)*L+q*x)

lemma bump_smooth : ContDiff ℝ ∞ bump := by
  apply ContDiff.sub <;> apply smoothTransition.contDiff.comp <;> fun_prop

lemma safe_smooth : ContDiff ℝ ∞ safeLog := by
  apply ContDiff.add contDiff_id
  exact (smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)

lemma profile_smooth : ContDiff ℝ ∞ (Function.uncurry profile) := by
  exact (contDiff_fst.mul (bump_smooth.comp contDiff_snd)).div
    (safe_smooth.comp (by fun_prop)) (fun _ => (safe_pos _).ne')

end Scalar

end Degree
