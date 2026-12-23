import Degree.Remove
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {f : ℂ → ℂ} {K : Set ℂ}

lemma finite_zeros (hf : Differentiable ℂ f) (hp : f 1 ≠ 0) (hK : IsCompact K) :
    {z ∈ K | f z = 0}.Finite := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have he := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left (fun h => hp (h (Set.mem_univ _)))
  have hv : {z | f z ≠ 0} ∈ codiscreteWithin K :=
    he.filter_mono (codiscreteWithin.mono (Set.subset_univ _))
  have hc := isClosed_sdiff_of_codiscreteWithin hv hK.isClosed
  have hd := discreteTopology_of_codiscreteWithin hv
  rw [Set.inter_comm] at hd
  exact (IsCompact.finite (hK.of_isClosed_subset hc Set.diff_subset) hd).subset
    fun z hz => ⟨hz.1,fun hn => hn hz.2⟩

lemma extract_factor (hf : Differentiable ℂ f) (hp : f 1 ≠ 0) (a : ℂ) :
    ∃ n : ℕ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧
      f = fun z => (z-a)^n * g z := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hz : ¬∀ᶠ z in 𝓝 a, f z = 0 := fun h =>
    hp (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ a) h (Set.mem_univ _))
  obtain ⟨n,g,hg,h0,he⟩ := (hf.analyticAt a).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  let u := Function.update (fun z => f z/(z-a)^n) a (g a)
  have hq (z : ℂ) (hn : z ≠ a) : u z = f z / (z-a)^n :=
    Function.update_of_ne hn _ _
  have hu : u =ᶠ[𝓝 a] g := by
    filter_upwards [he] with z h
    by_cases hn : z = a
    · simp [hn,u]
    · rw [hq z hn,h,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hn))]
  refine ⟨n,u,?_,by simpa only [hu.eq_of_nhds] using h0,?_⟩
  · intro z
    by_cases hz : z = a
    · exact hz.symm ▸ hg.differentiableAt.congr_of_eventuallyEq hu
    · exact ((hf z).div (((differentiableAt_id.sub_const a).pow n))
        (pow_ne_zero _ (sub_ne_zero.mpr hz))).congr_of_eventuallyEq
          (eventually_ne_nhds hz |>.mono hq)
  · funext z
    by_cases hz : z = a
    · subst z
      rw [hu.eq_of_nhds]
      exact he.self_of_nhds
    · rw [hq _ hz, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hz))]

end Degree
