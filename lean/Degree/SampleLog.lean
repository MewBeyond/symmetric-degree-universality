import Degree.Profile

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
namespace Scalar

def base (k : ℕ) : ℝ := k*L
def factor (k : ℕ) : ℝ := (logCost k)⁻¹
def loc (k n : ℕ) : ℝ := log n - base k

lemma factor_pos (k : ℕ) : 0 < factor k := inv_pos.mpr (lc_pos _)
lemma factor_le (k : ℕ) : factor k ≤ 1 := inv_le_one_of_one_le₀ (lc_ge _)

lemma dilation (k : ℕ) (u : ℝ) : exp (base k * u) = dy k u := by
  rw [base,L,dy,rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

lemma sample_bump {n : ℕ} (h : 0 < n) (k : ℕ) :
    bump (loc k n) = weight k n := by
  simp only [bump,loc,base,L,exp_sub,exp_nat_mul,
    exp_log (by positivity : (0:ℝ)<n),exp_log (by norm_num : (0:ℝ)<2),weight,cutoff,
    pow_succ,div_div]

lemma denominator (k n : ℕ) :
    (1-factor k)*L+factor k*loc k n = factor k * log n := by
  unfold loc base factor logCost
  have hp : (k:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

lemma log_scale {k n : ℕ} (h : weight k n ≠ 0) :
    L/2 ≤ factor k * log n := by
  have hn : 2^k < n := lt_of_not_ge (mt weight_low h)
  have h1 : 2 ≤ n := by
    have : 0 < (2:ℕ)^k := by positivity
    omega
  unfold factor logCost
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  have hh := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤n by exact_mod_cast h1)
  have he := log_le_log (by positivity : 0<(2:ℝ)^k) (show (2:ℝ)^k ≤ n by exact_mod_cast hn.le)
  rw [log_pow] at he
  unfold L
  linarith

lemma sample (k n : ℕ) : profile (factor k) (loc k n)*log n = weight k n := by
  rcases eq_or_ne n 0 with h|h
  · simp [h,weight_low (p:=0) (k:=k) (Nat.zero_le _)]
  rw [profile,denominator,sample_bump (Nat.pos_of_ne_zero h)]
  by_cases hv : weight k n = 0
  · simp [hv]
  rw [safe_exact (log_scale hv)]
  have hx : 0 < factor k * log n := (half_pos posL).trans_le (log_scale hv)
  rw [div_mul_eq_mul_div,div_eq_iff hx.ne']
  ring

end Scalar

end Degree
