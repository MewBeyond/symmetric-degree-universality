import Degree.Canvas

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {g : ℂ → ℂ} {x y : ℂ}

/-- Joint continuity, including the moving diagonal. -/
lemma dd_same (h : AnalyticAt ℂ g x) :
    ContinuousAt (fun w : ℂ × ℂ => dslope g w.2 w.1) (x,x) := by
  have hs : HasStrictDerivAt g (deriv g x) x := h.hasStrictFDerivAt.hasStrictDerivAt
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  have ht : ContinuousAt (fun w : ℂ × ℂ => deriv g w.1) (x,x) :=
    ContinuousAt.comp (f:=Prod.fst) (g:=deriv g) (x:=(x,x)) h.deriv.continuousAt continuousAt_fst
  filter_upwards [hs.isLittleO.bound (half_pos he),Metric.continuousAt_iff'.mp ht ε he]
    with w hw hl
  rw [dslope_same]
  by_cases h' : w.1 = w.2
  · rw [← h',dslope_same]
    exact hl
  change ‖g w.1 - g w.2 - (w.1-w.2) * deriv g x‖ ≤ ε/2 * ‖w.1-w.2‖ at hw
  rw [dslope_of_ne g h',slope_def_field,dist_eq_norm,div_sub' (sub_ne_zero.mpr h'),
    norm_div]
  exact ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h'))).mpr hw).trans_lt
    (half_lt_self he)

lemma dd_cont (hx : AnalyticAt ℂ g x) (hy : AnalyticAt ℂ g y) :
    ContinuousAt (fun w : ℂ × ℂ => dslope g w.2 w.1) (x,y) := by
  by_cases h : x = y
  · subst x
    exact dd_same hy
  have hu : ContinuousAt (fun w : ℂ × ℂ => (g w.1 - g w.2)/(w.1-w.2)) (x,y) :=
    ((hx.continuousAt.comp (f:=Prod.fst) continuousAt_fst).sub
      (hy.continuousAt.comp (f:=Prod.snd) continuousAt_snd)).div
        (continuousAt_fst.sub continuousAt_snd) (sub_ne_zero.mpr h)
  apply hu.congr
  filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
    (show (x,y) ∈ {p : ℂ × ℂ | p.1 ≠ p.2} from h)] with w hw
  rw [dslope_of_ne g hw,slope_def_field]

lemma dd_hol (hx : AnalyticAt ℂ g x) (y : ℂ) :
    AnalyticAt ℂ (dslope g y) x := by
  by_cases h : x = y
  · subst y
    have ho : IsOpen {z | AnalyticAt ℂ g z} :=
      isOpen_iff_mem_nhds.mpr fun _ hz => AnalyticAt.eventually_analyticAt hz
    exact ((Complex.differentiableOn_dslope (ho.mem_nhds hx)).2
      (fun z hz => (AnalyticAt.differentiableAt hz).differentiableWithinAt)).analyticOnNhd
        ho x hx
  · apply (((hx.sub (analyticAt_const (v:=g y))).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr h))).congr
    filter_upwards [eventually_ne_nhds h] with z hz
    rw [dslope_of_ne g hz,slope_def_field]
    rfl

end Degree
