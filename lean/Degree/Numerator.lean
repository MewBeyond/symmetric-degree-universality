import Degree.Reciprocal

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Panel

variable {K : Panel} {L : K.Dual} {g : ℂ → ℂ}

lemma num_identity (h : AnalyticOnNhd ℂ g K.body) (L : K.Dual) {z : ℂ}
    (hz : z ∈ K.safe) :
    numerator L g z =
      L (K.view (fun s => dslope g s (1-z))) + g (1-z) * cauchy L z := by
  have ht := kernel_cont hz
  have he : Set.EqOn (fun s => g s * kernel z s - g (1-z) * kernel z s)
      (fun s => dslope g s (1-z)) K.body := by
    intro s hs
    have ha : 1-z ≠ s := fun e => hz (e.symm ▸ hs)
    dsimp only
    rw [dslope_of_ne g ha,slope_def_field,kernel,← sub_mul]
    rw [show 1-z-s = -(s+z-1) by ring,← neg_sub (g s),neg_div_neg_eq,div_eq_mul_inv]
  have hv := K.view_congr ((h.continuousOn.mul ht).sub (continuousOn_const.mul ht)) he
  rw [view_sub (h.continuousOn.mul ht) (continuousOn_const.mul ht),view_mul ht] at hv
  rw [← hv,map_sub,map_smul,smul_eq_mul,numerator,cauchy,sub_add_cancel]

lemma num_entire (h : AnalyticOnNhd ℂ g K.body) {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (he : Set.EqOn F (cauchy L) K.safe) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ Set.EqOn G (numerator L g) K.safe := by
  let A := fun z => L (K.view (fun s => dslope g s (1-z))) + g (1-z)*F z
  have ha : Set.EqOn A (numerator L g) K.safe := fun z hz => by
    unfold A
    rw [he hz,num_identity h _ hz]
  refine ⟨A,fun z => ?_,ha⟩
  by_cases hz : z ∈ K.safe
  · exact (num_hol L h z hz).differentiableAt.congr_of_eventuallyEq
      (ha.eventuallyEq_of_mem (K.safe_open.mem_nhds hz))
  have h' : AnalyticAt ℂ g (1-z) := h _ (not_not.mp hz)
  exact ((L.analyticAt _ |>.comp
    (f:=fun w => K.view (fun s => dslope g s (1-w))) (dd_view h z h')).add
      ((h'.comp (f:=fun w => 1-w) (analyticAt_const.sub analyticAt_id)).mul
        (hf.analyticAt z))).differentiableAt

lemma num_rescale (h : ContinuousOn g K.body) (L : K.Dual) {z : ℂ}
    (hz : z ∈ K.safe) :
    (z-1) * numerator L g z =
      L (K.view g) - numerator L (fun s => s*g s) z := by
  have ht := kernel_cont hz
  have he : Set.EqOn (fun s => (z-1) * (g s * kernel z s))
      (fun s => g s - s*g s * kernel z s) K.body := by
    intro s hs
    have hh := away hz hs
    unfold kernel
    field_simp
    ring
  have hv := K.view_congr (continuousOn_const.mul (h.mul ht)) he
  have hh : ContinuousOn (fun s : ℂ => s * g s * kernel z s) K.body :=
    (continuousOn_id.mul h).mul ht
  rw [view_sub h hh,view_mul (h.mul ht)] at hv
  have := congrArg L hv
  rw [map_smul,smul_eq_mul,map_sub] at this
  exact this

end Panel

end Degree
