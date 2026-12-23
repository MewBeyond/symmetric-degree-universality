import Degree.Glue

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Panel

variable {K : Panel} {C : ℂ → ℂ} {t : Finset ℂ} {m : ℂ → ℕ} {H : ℂ → ℂ}

def stepSum (t : Finset ℂ) (m : ℂ → ℕ) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ a ∈ t, (m a:ℂ) * A (z + (1-a))

lemma widen (h : AnalyticOnNhd ℂ C K.safe) {δ c : ℝ}
    (hc : c ≤ 1) (hd : 0 < δ) (ht : ∀ a ∈ t, δ ≤ 1-a.re)
    (hu : AnalyticOnNhd ℂ H K.door)
    (hr : ∀ z ∈ K.door, 1 < z.re → C z = H z + stepSum t m C z)
    (ha : K.Reaches C c) : K.Reaches C (c-δ) := by
  obtain ⟨A,hA,he⟩ := ha
  let V := K.zone (c-δ)
  have hh : AnalyticOnNhd ℂ (fun z => H z + stepSum t m A z) V := by
    intro z hz
    have h0 : c-δ < z.re := hz.2
    apply (hu z hz.1).add
    refine analytic_sum (f:=fun a z => (m a:ℂ) * A (z+(1-a))) (fun a ha => ?_)
    have hw : z+(1-a) ∈ half c := by
      show c < (z+(1-a)).re
      rw [Complex.add_re,Complex.sub_re,Complex.one_re]
      linarith [ht a ha]
    exact analyticAt_const.mul ((hA _ (Or.inr hw)).comp
      (f:=fun w => w+(1-a)) (analyticAt_id.add analyticAt_const))
  have hx : Set.EqOn C (fun z => H z + stepSum t m A z) (K.safe ∩ V) := by
    apply agree (by linarith) h hh
    intro z hz h1
    rw [hr z hz.1 h1]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have hb : 1 < (z+(1-a)).re := by
      rw [Complex.add_re,Complex.sub_re,Complex.one_re]
      linarith [ht a ha]
    rw [he (K.far hb)]
  obtain ⟨D,hD,he'⟩ := analytic_glue K.safe_open (K.zone_open _) h hh hx
  refine ⟨D,fun z hz => hD z ?_,he'⟩
  rcases hz with hz|hz
  · exact Or.inl hz
  by_cases h0 : z ∈ K.safe
  · exact Or.inl h0
  · exact Or.inr ⟨K.door_covers h0,hz⟩

lemma finite_gap (ht : ∀ a ∈ t, a.re < 1) :
    ∃ δ > (0:ℝ), ∀ a ∈ t, δ ≤ 1-a.re := by
  rcases t.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨a,ha,hmin⟩ := t.exists_min_image (fun a => 1-a.re) h
  exact ⟨1-a.re,sub_pos.mpr (ht a ha),hmin⟩

theorem continue_transform (h : AnalyticOnNhd ℂ C K.safe)
    (ht : ∀ a ∈ t, a.re < 1) (hu : AnalyticOnNhd ℂ H K.door)
    (hr : ∀ z ∈ K.door, 1 < z.re → C z = H z + stepSum t m C z) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Set.EqOn F C K.safe := by
  obtain ⟨δ,hδ,hg⟩ := finite_gap ht
  have step (n : ℕ) : K.Reaches C (1-n*δ) := by
    induction n with
    | zero => simpa using start h
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
      exact widen h (sub_le_self _ (by positivity)) hδ hg hu hr ih
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  obtain ⟨A,hA,he⟩ := step n
  refine ⟨A,fun z => (hA z ?_).differentiableAt,he⟩
  by_cases hz : z ∈ K.safe
  · exact Or.inl hz
  · exact Or.inr (show 1-n*δ < z.re by
      linarith [(K.door_covers hz).1.1,(div_lt_iff₀ hδ).mp hn])

end Panel

end Degree
