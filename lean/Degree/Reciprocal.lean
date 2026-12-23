import Degree.Divided
import Degree.Continuation

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

def kernel (z s : ℂ) : ℂ := (s+z-1)⁻¹

namespace Panel

variable {K : Panel} {g : ℂ → ℂ} {z s : ℂ}

lemma away (hz : z ∈ K.safe) (hs : s ∈ K.body) : s+z-1 ≠ 0 := by
  intro h
  have : 1-z = s := by linear_combination -h
  apply hz
  rwa [this]

lemma kernel_cont (hz : z ∈ K.safe) : ContinuousOn (kernel z) K.body :=
  ((continuous_id.continuousOn.add continuousOn_const).sub continuousOn_const).inv₀
    (fun _ => away hz)

abbrev Dual (K : Panel) := K.Screen →L[ℂ] ℂ

def cauchy (L : K.Dual) (z : ℂ) := L (K.view (kernel z))

def numerator (L : K.Dual) (g : ℂ → ℂ) (z : ℂ) :=
  L (K.view (fun s => g s * kernel z s))

lemma num_hol (L : K.Dual) (h : AnalyticOnNhd ℂ g K.body) :
    AnalyticOnNhd ℂ (numerator L g) K.safe := by
  have ht : AnalyticOnNhd ℂ (fun z => K.view (fun s => g s * kernel z s)) K.safe := by
    refine view_hol K.safe_open (F:=fun z s => g s * kernel z s)
      (fun z hz s hs => ?_) (fun z hz s hs => ?_)
    · exact ((h s hs).continuousAt.comp (f:=Prod.snd) (x:=(z,s)) continuousAt_snd).mul
        (((continuousAt_snd.add continuousAt_fst).sub continuousAt_const).inv₀ (away hz hs))
    · exact analyticAt_const.mul (((analyticAt_const.add analyticAt_id).sub
        analyticAt_const).inv (away hz hs))
  exact fun z hz => (L.analyticAt _).comp (f:=fun z =>
    K.view (fun s => g s * kernel z s)) (ht z hz)

lemma cauchy_hol (L : K.Dual) :
    AnalyticOnNhd ℂ (cauchy L) K.safe := by
  have h := num_hol L (show AnalyticOnNhd ℂ (fun _ => 1) K.body from analyticOnNhd_const)
  unfold numerator at h
  simpa only [one_mul] using h

lemma dd_view (h : AnalyticOnNhd ℂ g K.body) :
    AnalyticOnNhd ℂ (fun z => K.view (fun s => dslope g s (1-z)))
      {z | AnalyticAt ℂ g (1-z)} := by
  have ho : IsOpen {z | AnalyticAt ℂ g z} :=
    isOpen_iff_mem_nhds.mpr fun _ hz => AnalyticAt.eventually_analyticAt hz
  refine view_hol (ho.preimage (continuous_const.sub continuous_id))
    (F:=fun z s => dslope g s (1-z)) (fun z hz s hs => ?_) (fun z hz s _ => ?_)
  · exact (dd_cont hz (h s hs)).comp (f:=fun p : ℂ × ℂ => (1-p.1,p.2)) (x:=(z,s))
      ((continuousAt_const.sub continuousAt_fst).prodMk continuousAt_snd)
  · exact (dd_hol hz s).comp (f:=fun z => 1-z) (analyticAt_const.sub analyticAt_id)

end Panel

end Degree
