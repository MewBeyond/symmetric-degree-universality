import Degree.InvertTest

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real MeasureTheory Metric
namespace Scalar

def transform (q : ℝ) (z : ℂ) := ∫ y, test (q,z) y

lemma transform_diff (q : ℝ) : Differentiable ℂ (transform q) := by
  let F (z : ℂ) (y : ℝ) := test (q,z) y
  let G (z : ℂ) (y : ℝ) := test (q,z) y * y
  let B := Set.Icc (0:ℝ) (2*L)
  have eq : transform q = fun z => ∫ y in B, F z y := funext fun z =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => away h)).symm
  rw [eq]
  intro z
  have hc : Continuous (Function.uncurry G) :=
    (smooth_test.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk
      continuous_snd)).mul (Complex.continuous_ofReal.comp continuous_snd)
  have hk : IsCompact B := isCompact_Icc
  obtain ⟨M,hM⟩ := ((isCompact_closedBall z 1).prod hk).exists_bound_of_continuousOn
    hc.continuousOn
  have hg' : Continuous (G z) := (smooth_single (q,z)).continuous.mul Complex.continuous_ofReal
  have hI : Integrable (F z) := by simpa [F] using test_int (q,z) 0
  have he (x : ℂ) (y : ℝ) : HasDerivAt (fun u => F u y) (G x y) x := by
    have hd := ((hasDerivAt_id' x).mul_const (y:ℂ)).cexp.const_mul (profile q y:ℂ)
    simpa only [one_mul,F,G,test,mul_assoc] using hd
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict B) (F:=F) (F':=G) (x₀:=z) (bound:=fun _ => M)
    zero_lt_one (Eventually.of_forall fun x => (smooth_single (q,x)).continuous.aestronglyMeasurable)
    hI.integrableOn hg'.aestronglyMeasurable
    ((ae_restrict_mem hk.measurableSet).mono fun y hy x hx => hM (x,y) ⟨ball_subset_closedBall hx,hy⟩)
    (integrableOn_const hk.measure_lt_top.ne)
    (ae_of_all _ fun y x _ => he x y)
  exact hd.2.differentiableAt

lemma vertical (q : ℝ) (v : ℂ) (t : ℝ) :
    transform q (v + t*Complex.I) = osc (q,v) t := by
  rw [transform,osc_eval]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [test]
  rw [mul_left_comm,← Complex.exp_add]
  push_cast
  ring_nf

def pairKernel (k : ℕ) (s z : ℂ) :=
  (twoPi:ℂ)⁻¹ * Complex.exp ((z-s)*base k) * transform (factor k) (z-s)

lemma entire (k : ℕ) (s : ℂ) : Differentiable ℂ (pairKernel k s) :=
  (differentiable_const _ |>.mul (((differentiable_id.sub_const s).mul_const _).cexp)).mul
    ((transform_diff _).comp (differentiable_id.sub_const s))

end Scalar

end Degree
