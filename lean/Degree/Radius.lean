import Degree.Proportions

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory
namespace Random

variable {f : Dials → ℝ}

lemma measure_limit {l : Filter ℝ} [l.IsCountablyGenerated]
    (hm : AEMeasurable f law) {g : Dials → ℝ}
    (hg : ∀ᵐ z ∂law, Tendsto (fun t : ℝ => if f z < t then (1:ℝ) else 0) l (𝓝 (g z))) :
    Tendsto (fun t => law.real {z | f z < t}) l (𝓝 (∫ z, g z ∂law)) := by
  simp_rw [← probability hm]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1) _ _
    (integrable_const _) hg
  · apply Eventually.of_forall
    intro t
    have ht := (aemeasurable_const (b:=(1:ℝ))).indicator₀
      (nullMeasurableSet_lt hm (aemeasurable_const (b:=t)))
    exact ht.aestronglyMeasurable
  · exact Eventually.of_forall (fun _ => ae_of_all _ fun _ => by split <;> simp)

theorem measure_continuous (hm : AEMeasurable f law)
    (hn : ∀ x, ∀ᵐ z ∂law, f z ≠ x) : Continuous (fun t => law.real {z | f z < t}) := by
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  change Tendsto _ (𝓝 x) (𝓝 (law.real {z | f z < x}))
  rw [← probability hm x]
  apply measure_limit hm
  filter_upwards [hn x] with z hz
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hz with h|h
  · filter_upwards [lt_mem_nhds h] with t ht
    exact (if_pos h).trans (if_pos ht).symm
  · filter_upwards [gt_mem_nhds h] with t ht
    exact (if_neg h.not_gt).trans (if_neg ht.not_gt).symm

lemma measure_all (hm : AEMeasurable f law) :
    Tendsto (fun t => law.real {z | f z < t}) atTop (𝓝 1) := by
  rw [← constant 1]
  apply measure_limit hm
  apply ae_of_all
  intro z
  exact tendsto_const_nhds.congr' ((eventually_gt_atTop (f z)).mono
    fun _ h => (if_pos h).symm)

end Random

end Degree
