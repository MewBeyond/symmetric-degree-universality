import Degree.Modulate

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

lemma sine_mul_nat (j : ℕ) (x : ℝ) :
    |sin (j*x)| ≤ j * |sin x| := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [add_mul, one_mul, sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

lemma W_small {M : ℕ} (hm : 0 < M) {x : ℝ} (h : 2*M*|sin x| ≤ 1) :
    (M:ℝ) ≤ 16 * W M x := by
  have he : (M:ℝ)/2 ≤ (∑ j ∈ range M, cis (j*(2*x))).re := by
    rw [Complex.re_sum]
    have hu : (M:ℝ)/2 = ∑ _j ∈ range M, (1:ℝ)/2 := by
      rw [sum_const,card_range,nsmul_eq_mul];ring
    rw [hu]
    apply sum_le_sum
    intro j hj
    rw [cis_re, show (j:ℝ)*(2*x)=2*(j*x) by ring]
    have hjm : (j:ℝ) ≤ M := by exact_mod_cast (mem_range.mp hj).le
    have hs : |sin (j*x)| ≤ 1/2 :=
      (sine_mul_nat j x).trans ((mul_le_mul_of_nonneg_right hjm (abs_nonneg _)).trans
        (by linarith))
    rw [abs_le] at hs
    nlinarith [sin_sq_eq_half_sub (j*x)]
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have hv := he.trans (Complex.re_le_norm _)
  unfold W tri
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith only [pow_le_pow_left₀ (by positivity) hv 4]

def fieldW (L : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (L+1), W (2^i) x

lemma fieldW_nonneg (L : ℕ) (x : ℝ) : 0 ≤ fieldW L x :=
  sum_nonneg fun _ _ => W_nonneg _ _

lemma W_cover (L : ℕ) {x : ℝ} (h : 1 ≤ 4*(2:ℝ)^L*|sin x|) :
    |sin x|⁻¹ ≤ 64 * fieldW L x := by
  induction L with
  | zero =>
    simp only [fieldW, Nat.zero_add, sum_range_one, pow_zero,W_one,mul_one] at *
    have hs : 0 < |sin x| := by linarith
    rw [inv_le_iff_one_le_mul₀ hs]
    linarith
  | succ L ih =>
    rw [fieldW, sum_range_succ, ← fieldW]
    by_cases ht : 1 ≤ 4*(2:ℝ)^L*|sin x|
    · linarith [ih ht, W_nonneg (2^(L+1)) x]
    have hu : 2*((2^(L+1) : ℕ):ℝ)*|sin x| ≤ 1 := by
      push_cast; rw [pow_succ]; linarith
    have hw := W_small (by positivity : 0 < (2:ℕ)^(L+1)) hu
    push_cast at hw
    have hs : 0 < |sin x| := by
      by_contra! hf
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*(2:ℝ)^(L+1)) hf]
    have hv := (inv_le_iff_one_le_mul₀ hs).mpr h
    linarith [fieldW_nonneg L x]

end Degree
