import Degree.Transform
import Mathlib.Analysis.Distribution.FourierSchwartz

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real MeasureTheory FourierTransform

namespace Scalar

def twoPi : ℝ := 2*π

lemma twoPi_pos : 0 < twoPi := by unfold twoPi;positivity

lemma test_ft_int (p : Param) : Integrable (𝓕 (test p)) := by
  have hh : HasCompactSupport (test p) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=0) (b:=2*L)) ?_
    simpa using iter_support p 0
  let F := hh.toSchwartzMap (smooth_single p)
  exact ((SchwartzMap.fourierTransformCLM ℂ) F).integrable

/-- Ordinary Fourier inversion with angular frequency and the positive sign
in the forward transform. -/
theorem inversion (p : Param) (x : ℝ) :
    (∫ t : ℝ, Complex.exp (↑(-t*x) * Complex.I) * osc p t) = (twoPi:ℂ) * test p x := by
  have ht : Integrable (test p) := by simpa using test_int p 0
  have hi := congrFun ((smooth_single p).continuous.fourier_inversion ht (test_ft_int p)) x
  rw [fourierIntegralInv_eq'] at hi
  have hv := Measure.integral_comp_mul_left
    (fun v : ℝ => Complex.exp (↑(2*π*inner ℝ v x) * Complex.I) • 𝓕 (test p) v)
    ((-2*π)⁻¹)
  rw [inv_inv,show |-2*π| = twoPi by rw [neg_mul,abs_neg]; exact abs_of_pos twoPi_pos,
    Complex.real_smul,hi] at hv
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) hv
  dsimp only
  rw [smul_eq_mul,osc]
  congr 4
  change -t*x = 2*π*(x*((-2*π)⁻¹*t))
  field_simp

end Scalar

end Degree
