import Degree.Numerator
import Mathlib.Analysis.Complex.Liouville

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Panel

variable {K : Panel} {g : ℂ → ℂ}

lemma eventually_away (K : Panel) : ∀ᶠ z in cocompact ℂ, z ∈ K.safe := by
  filter_upwards [K.door_compact.compl_mem_cocompact] with z hz
  exact by_contra (fun h => hz (K.door_closed (K.door_covers h)))

lemma num_zero (L : K.Dual) (h : ContinuousOn g K.body) :
    Tendsto (numerator L g) (cocompact ℂ) (𝓝 0) := by
  suffices Tendsto (fun z => K.view (fun s => g s * kernel z s)) (cocompact ℂ) (𝓝 0) by
    simpa only [Function.comp_def,map_zero,numerator] using
      ((L.continuous.tendsto _).comp this)
  obtain ⟨B,hB⟩ := K.compact.exists_bound_of_continuousOn h
  obtain ⟨A,hA⟩ := K.compact.exists_bound_of_continuousOn
    (f:=fun s : ℂ => 1-s) (continuousOn_const.sub continuousOn_id)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [K.eventually_away,tendsto_norm_cocompact_atTop.eventually
    (eventually_gt_atTop (A+B/(ε/2)))] with z hz hZ
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr ?_) (half_lt_self he)
  intro x
  rw [view_at (h.mul (kernel_cont hz)),kernel,norm_mul,norm_inv,← div_eq_mul_inv]
  have hx := hA _ x.property
  have h1 : B/(ε/2) < ‖(x:ℂ)+z-1‖ := by
    have hl := norm_sub_norm_le z (1-x)
    rw [show z-(1-x) = (x:ℂ)+z-1 by ring] at hl
    linarith
  rw [div_le_iff₀ (norm_pos_iff.mpr (away hz x.property)),mul_comm]
  exact (hB _ x.property).trans ((div_lt_iff₀ (half_pos he)).mp h1).le

theorem annihilate {L : K.Dual} {F : ℂ → ℂ}
    (hf : Differentiable ℂ F) (he : Set.EqOn F (cauchy L) K.safe)
    (h : AnalyticOnNhd ℂ g K.body) : L (K.view g) = 0 := by
  obtain ⟨G,hG,he'⟩ := num_entire h hf he
  have ht : Tendsto (fun z => (z-1)*G z) (cocompact ℂ) (𝓝 (L (K.view g))) := by
    have h0 : ContinuousOn (fun s : ℂ => s * g s) K.body :=
      continuousOn_id.mul h.continuousOn
    have hu := (num_zero L h0).const_sub (L (K.view g))
    rw [sub_zero] at hu
    apply hu.congr'
    filter_upwards [K.eventually_away] with z hz
    rw [he' hz,num_rescale h.continuousOn L hz]
  have hd : Differentiable ℂ (fun z => (z-1)*G z) :=
    (differentiable_id.sub_const 1).mul hG
  simpa only [sub_self,zero_mul] using
    (hd.apply_eq_of_tendsto_cocompact 1 ht).symm

end Panel

end Degree
