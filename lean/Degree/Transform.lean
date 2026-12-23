import Degree.WaveTest
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real MeasureTheory FourierTransform
open scoped ContDiff
namespace Scalar

def box (R : ℝ) := Set.Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) R

lemma box_compact (R : ℝ) : IsCompact (box R) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

lemma fourier_bound (R : ℝ) (n : ℕ) :
    ∃ B > (0:ℝ), ∀ p ∈ box R, ∀ u : ℝ,
      ‖𝓕 (iteratedDeriv n (test p)) u‖ ≤ B := by
  obtain ⟨M,hM⟩ := ((box_compact R).prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*L))).exists_bound_of_continuousOn
    (smooth_iter n).continuous.continuousOn
  have hl := posL
  refine ⟨(|M|+1) * (2*L),by positivity, fun p hp u => ?_⟩
  rw [Real.fourierIntegral_eq',← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=Set.Icc (0:ℝ) (2*L))]
  · have hv : volume.real (Set.Icc (0:ℝ) (2*L)) = 2*L := by
      rw [volume_real_Icc,sub_zero,max_eq_left (by positivity)]
    conv_rhs => rw [← hv]
    apply norm_setIntegral_le_of_norm_le_const (isCompact_Icc.measure_lt_top)
    intro y hy
    rw [norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact (hM (p,y) ⟨hp,hy⟩).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  · intro x hx
    have hh : iteratedDeriv n (test p) x = 0 :=
      not_not.mp fun h => hx (iter_support p n h)
    rw [hh,smul_zero]

def osc (p : Param) (t : ℝ) : ℂ := 𝓕 (test p) ((-2*π)⁻¹*t)

lemma osc_eval (p : Param) (t : ℝ) :
    osc p t = ∫ y : ℝ, Complex.exp (↑(t*y) * Complex.I) * test p y := by
  rw [osc,Real.fourierIntegral_eq']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [smul_eq_mul,show -2*π*inner ℝ y ((-2*π)⁻¹*t) = t*y by
    change -2*π*((-2*π)⁻¹*t * y) = t*y
    field_simp]

lemma osc_five (p : Param) (t : ℝ) :
    ‖𝓕 (iteratedDeriv 5 (test p)) ((-2*π)⁻¹*t)‖ = |t|^5 * ‖osc p t‖ := by
  rw [fourierIntegral_iteratedDeriv (N:=⊤) (smooth_single p) (fun k _ => test_int p k) le_top]
  dsimp only
  rw [norm_smul,norm_pow,show 2*(π:ℂ)*Complex.I*↑((-2*π)⁻¹*t) =
      -(t:ℂ)*Complex.I by push_cast;field_simp,
    norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  rfl

end Scalar

end Degree
