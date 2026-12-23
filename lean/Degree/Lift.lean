import Degree.Glue
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Metric MeasureTheory
open scoped NNReal

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

lemma evaluate_circle {f : ℂ → C(X,ℂ)} {c : ℂ} {r : ℝ}
    (hf : CircleIntegrable f c r) (x : X) :
    (∮ z in C(c,r), f z) x = ∮ z in C(c,r), (f z) x := by
  have he := (ContinuousMap.evalCLM ℂ (M:=ℂ) x).intervalIntegral_comp_comm hf.out
  simp only [map_smul,ContinuousMap.evalCLM_apply] at he
  exact he.symm

/-- Lift holomorphy in a parameter to the uniform norm. The proof uses
the vector-valued Cauchy series and point evaluations. -/
theorem lift_hol {U : Set ℂ} (hu : IsOpen U) {f : ℂ → C(X,ℂ)}
    (hc : ContinuousOn f U)
    (hf : ∀ x, AnalyticOnNhd ℂ (fun z => f z x) U) :
    AnalyticOnNhd ℂ f U := by
  intro c h
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds h)
  let R : ℝ≥0 := ⟨r,hr.le⟩
  have hh := hc.mono hs
  apply (hasFPowerSeriesOn_cauchy_integral (R:=R)
    ((hh.mono sphere_subset_closedBall).circleIntegrable hr.le) hr).analyticAt.congr
  filter_upwards [ball_mem_nhds c hr] with w hw
  have hd : ContinuousOn (fun z => (z-w)⁻¹ • f z) (sphere c r) := by
    apply ContinuousOn.smul _ (hh.mono sphere_subset_closedBall)
    apply (continuous_id.continuousOn.sub continuousOn_const).inv₀
    intro z hz
    apply sub_ne_zero.mpr
    intro he
    change z = w at he
    subst z
    exact (mem_ball.mp hw).ne (mem_sphere.mp hz)
  ext x
  rw [ContinuousMap.smul_apply,show (R:ℝ) = r from rfl,evaluate_circle (hd.circleIntegrable hr.le)]
  simp only [ContinuousMap.smul_apply]
  apply Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (s:=∅) Set.countable_empty hw
  · exact (hf x).continuousOn.mono hs
  · exact fun y hy => (hf x y (hs (ball_subset_closedBall hy.1))).differentiableAt

end Degree
