import Degree.FirstLimit
import Degree.HigherLimit
import Degree.EulerGerm

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E : Curve}

/-- Compact-by-compact limit on the full zero-free half-plane. -/
theorem drift_limit (h : SmoothPrime E) :
    TendstoLocallyUniformlyOn (fun d s => raw E d s / dim d)
      (drift E) atTop (half (1/2)) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (open_half _)]
  intro K hu hk
  obtain ⟨σ,R,hs,hr,hb⟩ := compact_margin hk hu
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [first_tiny h hs hr (half_pos hε),higher_tiny E hs (half_pos hε)]
    with d hp hh
  intro s hsk
  obtain ⟨ha,hR⟩ := hb s hsk
  rw [dist_comm,dist_eq_norm,raw,add_div,add_sub_assoc]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hp s ha hR)
    (hh s ha)).trans_eq (add_halves _))

theorem raw_escapes (h : SmoothPrime E) (hs : HasSpike E) {a : ℝ} (ha : 1/2 < a) :
    Tendsto (fun d => (raw E d a).re) atTop atTop := by
  have ht := (drift_limit h).tendsto_at (a:=(a:ℂ)) ha
  have hp := drift_pos hs ha
  have hl : ∀ᶠ d in atTop, (drift E a).re / 2 < (raw E d a).re / dim d := by
    have hf := (Complex.continuous_re.continuousAt.tendsto.comp ht).eventually
      (lt_mem_nhds (half_lt_self hp))
    simpa only [Function.comp_apply,Complex.div_ofReal_re] using hf
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hl,dim_top.eventually (eventually_ge_atTop (b/((drift E a).re/2)))]
    with d hd hb
  exact ((div_le_iff₀ (half_pos hp)).mp hb).trans
    (by rw [mul_comm]; exact ((lt_div_iff₀ (dim_pos d)).mp hd).le)

end Degree
