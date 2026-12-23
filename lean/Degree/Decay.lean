import Degree.LogIntegral

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real MeasureTheory FourierTransform
namespace Scalar

lemma two_ranges {x M : ℝ} {t : ℝ} (hx : 0 ≤ x)
    (h : x ≤ M) (h' : |t|^5*x ≤ M) :
    x * (1+|t|)^3 ≤ 16*M * window t := by
  rw [window,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rcases le_total |t| 1 with hb|hb
  · have ht : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
    calc
      _ ≤ x*(1+1)^3*(1+1) := by gcongr
      _ ≤ _ := by linarith
  · have ht : t^2 ≥ 1 := by simpa using pow_le_pow_left₀ zero_le_one hb 2
    calc
      _ ≤ x*(|t|+|t|)^3*(t^2+t^2) := by gcongr
      _ = 16*(|t|^5*x) := by rw [show t^2 = |t|^2 from (sq_abs _).symm]; ring
      _ ≤ _ := by gcongr

lemma osc_bound (R : ℝ) :
    ∃ B > (0:ℝ), ∀ p ∈ box R, ∀ t : ℝ,
      ‖osc p t‖ * (1+|t|)^3 ≤ B * window t := by
  obtain ⟨M,hM,hm⟩ := fourier_bound R 0
  obtain ⟨N,hN,hn⟩ := fourier_bound R 5
  refine ⟨16*(M+N),by positivity,fun p hp t => two_ranges (norm_nonneg _) ?_ ?_⟩
  · apply le_trans _ (le_add_of_nonneg_right hN.le)
    simpa only [iteratedDeriv_zero] using hm _ hp ((-2*π)⁻¹*t)
  · rw [← osc_five]
    exact (hn p hp _).trans (le_add_of_nonneg_left hM.le)

lemma kernel_norm (k : ℕ) (s : ℂ) (x t : ℝ) :
    ‖line (pairKernel k s) x t‖ =
    twoPi⁻¹ * dy k (x - s.re) * ‖osc (factor k,x-s) t‖ := by
  rw [line,pairKernel,show (x:ℂ)+t*Complex.I-s = x-s+t*Complex.I by ring,vertical,
    norm_mul,norm_mul,norm_inv,Complex.norm_real,norm_of_nonneg twoPi_pos.le,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.sub_re,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
  rw [mul_comm (x-s.re),dilation]

end Scalar

/-- The smooth scalar inversion statement is discharged in the kernel. -/
theorem mellin : MellinInput := by
  intro R _
  obtain ⟨B,hb,hB⟩ := Scalar.osc_bound (2+R)
  refine ⟨Scalar.twoPi⁻¹*B,mul_pos (inv_pos.mpr Scalar.twoPi_pos) hb,fun k s hs =>
    ⟨Scalar.pairKernel k s,Scalar.entire k s,?_,Scalar.formula k s⟩⟩
  intro x hx t
  have hx' : 0 ≤ x := le_trans (by norm_num) hx.1
  have hv : (Scalar.factor k,(x:ℂ)-s) ∈ Scalar.box (2+R) := by
    refine ⟨⟨(Scalar.factor_pos k).le,Scalar.factor_le k⟩,Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hs)
    rw [Complex.norm_real,norm_of_nonneg hx']
    exact hx.2
  rw [Scalar.kernel_norm,mul_assoc _ ‖_‖]
  exact (mul_le_mul_of_nonneg_left (hB _ hv t)
    (mul_nonneg (inv_nonneg.mpr Scalar.twoPi_pos.le) (dy_pos _ _).le)).trans_eq (by ring)

end Degree
