import Degree.Lift

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real MeasureTheory Metric

variable {g : ℂ → ℂ} {c : ℂ} {r : ℝ}

def rim (c : ℂ) (r : ℝ) (g : ℂ → ℂ) :=
  ∫ t in (0:ℝ)..(2*π), ‖g (circleMap c r t)‖^2

lemma rim_nn (c : ℂ) (r : ℝ) (g : ℂ → ℂ) : 0 ≤ rim c r g :=
  intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)

lemma rim_int (hr : 0 < r) (h : ContinuousOn g (sphere c r)) :
    IntervalIntegrable (fun t => ‖g (circleMap c r t)‖^2) volume 0 (2*π) :=
  ((h.comp_continuous (continuous_circleMap _ _)
    (circleMap_mem_sphere c hr.le)).norm.pow 2).intervalIntegrable _ _

lemma half_circle (hr : 0 < r) {z : ℂ} (hz : z ∈ closedBall c (r/2)) (t : ℝ) :
    ‖deriv (circleMap c r) t •
        ((circleMap c r t-z)⁻¹ • (g (circleMap c r t))^2)‖ ≤
          2*‖g (circleMap c r t)‖^2 := by
  rw [norm_smul,norm_smul,norm_pow,norm_inv,deriv_circleMap,norm_mul,
    norm_circleMap_zero,Complex.norm_I,mul_one,abs_of_pos hr,← mul_assoc,← div_eq_mul_inv]
  have hd := dist_triangle (circleMap c r t) z c
  rw [mem_sphere.mp (circleMap_mem_sphere c hr.le t),dist_eq_norm] at hd
  have hh := mem_closedBall.mp hz
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

lemma inner_bound (hr : 0 < r) (hg : AnalyticOnNhd ℂ g (closedBall c r))
    {z : ℂ} (hz : z ∈ closedBall c (r/2)) :
    ‖g z‖^2 ≤ (2*π)⁻¹ * (2 * rim c r g) := by
  have hz' : z ∈ ball c r := mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self hr))
  have he := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (f:=fun w => g w ^ 2) (s:=∅) Set.countable_empty hz' (hg.continuousOn.pow 2)
    (fun w hw => ((hg _ (ball_subset_closedBall hw.1)).differentiableAt.pow 2))
  dsimp only at he
  rw [← norm_pow,← he,norm_smul,norm_inv,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_ofNat,Complex.norm_real,norm_of_nonneg pi_pos.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [rim,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.norm_integral_le_of_norm_le (by positivity)
    (ae_of_all _ fun t _ => half_circle hr hz t)
    ((rim_int hr (hg.continuousOn.mono sphere_subset_closedBall)).const_mul _)

end Degree
