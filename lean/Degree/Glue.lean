import Degree.Passage
import Degree.Pole

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma analytic_sum {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {z : ℂ} {f : ι → ℂ → V} {t : Finset ι}
    (h : ∀ i ∈ t, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun s => ∑ i ∈ t, f i s) z := by
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; exact analyticAt_const
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma analytic_glue {U V : Set ℂ} {f g : ℂ → ℂ}
    (ho : IsOpen U) (hp : IsOpen V)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g V) (he : Set.EqOn f g (U ∩ V)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (U ∪ V) ∧ Set.EqOn F f U := by
  refine ⟨fun z => if z ∈ U then f z else g z,fun z hz => ?_,fun x hx => if_pos hx⟩
  rcases hz with h|h
  · exact (hf z h).congr ((ho.eventually_mem h).mono (fun x hx => (if_pos hx).symm))
  · apply (hg z h).congr
    filter_upwards [hp.mem_nhds h] with w hw
    split
    next ht => exact (he (show w ∈ U ∩ V from ⟨ht,hw⟩)).symm
    next => rfl

namespace Panel

variable {K : Panel} {C : ℂ → ℂ}

/-- Agreement only near one point in the right corridor is sufficient. -/
lemma agree {A : ℂ → ℂ} {c : ℝ}
    (hc : c ≤ 1) (h : AnalyticOnNhd ℂ C K.safe)
    (hA : AnalyticOnNhd ℂ A (K.zone c))
    (he : ∀ z ∈ K.zone c, 1 < z.re → C z = A z) :
    Set.EqOn C A (K.safe ∩ K.zone c) := by
  have hl := K.way_in hc
  have hr : (⟨3/2,0⟩ : ℂ) ∈ half 1 := by show (1:ℝ) < 3/2; norm_num
  apply (h.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hA.mono Set.inter_subset_right) (K.passage hc) hl
  filter_upwards [(K.zone_open _).mem_nhds hl.2,(open_half _).mem_nhds hr] with w hw hw'
  exact he w hw hw'

def Reaches (K : Panel) (C : ℂ → ℂ) (c : ℝ) :=
  ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A (K.safe ∪ half c) ∧ Set.EqOn A C K.safe

lemma start (h : AnalyticOnNhd ℂ C K.safe) : K.Reaches C 1 :=
  ⟨C,fun _ hz => h _ (hz.elim id K.far),Set.eqOn_refl _ _⟩

end Panel

end Degree
