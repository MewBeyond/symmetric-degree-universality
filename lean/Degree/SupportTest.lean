import Degree.Weights

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma quiet_hol {T : ℂ → ℂ}
    (h : ∀ t : ℝ, ContinuousAt T (approach t 0)) : Quiet T := by
  intro t
  simpa only [Function.comp_apply,zero_mul] using
    u_limit.mul ((h t).tendsto.comp (approach_lim t))

lemma Quiet.sub {T U : ℂ → ℂ} (h : Quiet T) (k : Quiet U) :
    Quiet (fun z => T z - U z) := fun t => by
  simpa only [mul_sub,sub_zero] using (h t).sub (k t)

namespace Arena

variable {A : Arena}

lemma support_test {L : A.Obs} {T : ℂ → ℂ}
    (ht : AnalyticOnNhd ℂ T (half 0)) (hq : Quiet T)
    (he : ∀ z : ℂ, 1 < z.re → L (A.shiftRead zLog z) = T z)
    {v : A.Space} (hv : A.legal v) : L v = 0 := by
  have hf := front_test L ht he
  have hj : AnalyticOnNhd ℂ (jetTest (back L)) (half 0) :=
    fun z hz => ((back L).analyticAt _).comp (A.jets_hol z hz)
  have he' : Set.EqOn (jetTest (back L)) T (half 0) := by
    apply hj.eqOn_of_preconnected_of_eventuallyEq ht (convex_half 0).isPreconnected
      (z₀:=2) (show 0 < (2:ℂ).re by norm_num)
    filter_upwards [(open_half 1).mem_nhds (show (2:ℂ) ∈ half 1 from
      show 1 < (2:ℂ).re by norm_num)] with z hz
    have hu : AnalyticOnNhd ℂ (fun s => zLog (s+z)) A.K.body :=
      fun s hs => (zLog_analytic (Panel.far_re hz hs)).comp (f:=fun s => s+z)
        (analyticAt_id.add analyticAt_const)
    rw [← he z hz,pair_eval,shiftRead,read]
    simp only [hf _ hu,zero_add,jetTest]
  have hb : Quiet (jetTest (back L)) := by
    intro t
    apply (hq t).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have ha : approach t u ∈ half 0 := by
      show 0 < (approach t u).re
      rw [approach_re]
      exact hu
    rw [he' ha]
  obtain ⟨g,hg,hv⟩ := hv
  rw [pair_eval,eliminate hb,add_zero,← hv]
  exact hf _ hg

end Arena

end Degree
