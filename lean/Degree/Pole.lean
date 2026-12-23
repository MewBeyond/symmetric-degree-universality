import Degree.Subtract

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Removing the pole of the Riemann zeta function. -/
def zetaReg : ℂ → ℂ := Function.update (fun s => (s-1)*riemannZeta s) 1 1

@[simp] lemma reg_one : zetaReg 1 = 1 := Function.update_self _ _ _

lemma reg_germ {z : ℂ} (h : z ≠ 1) :
    zetaReg =ᶠ[𝓝 z] fun s => (s-1)*riemannZeta s :=
  (eventually_ne_nhds h).mono (fun _ ht => Function.update_of_ne ht _ _)

lemma reg_ne {z : ℂ} (h : 1 ≤ z.re) : zetaReg z ≠ 0 := by
  by_cases h1 : z = 1
  · simp [h1]
  rw [(reg_germ h1).eq_of_nhds]
  exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re h)

lemma reg_entire : Differentiable ℂ zetaReg := by
  have h (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ zetaReg s :=
    ((differentiableAt_id.sub_const (1:ℂ)).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq (reg_germ hs)
  intro s
  by_cases hs : s = 1
  · subst s
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (eventually_mem_nhdsWithin.mono h) (continuousAt_update_same.mpr
        riemannZeta_residue_one)).differentiableAt
  · exact h s hs

lemma pole_identity {s : ℂ} (hs : 1 < s.re) :
    zLog s = (s-1)⁻¹ - logDeriv zetaReg s := by
  have h : s ≠ 1 := by rintro rfl; simp at hs
  have he : logDeriv zetaReg s = logDeriv (fun w => (w-1)*riemannZeta w) s := by
    rw [logDeriv_apply,logDeriv_apply,(reg_germ h).deriv_eq,(reg_germ h).eq_of_nhds]
  rw [he,logDeriv_mul (f:=fun w => w-1) s (sub_ne_zero.mpr h)
    (riemannZeta_ne_zero_of_one_le_re hs.le) (differentiableAt_id.sub_const _)
    (differentiableAt_riemannZeta h),logDeriv_apply,deriv_sub_const,deriv_id'',
    logDeriv_apply,zLog]
  ring

lemma reg_analytic (z : ℂ) (h : 1 ≤ z.re) : AnalyticAt ℂ (logDeriv zetaReg) z :=
  ((reg_entire.analyticAt z).deriv.div (reg_entire.analyticAt z) (reg_ne h))

lemma zLog_analytic {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ zLog s := by
  have h : s ≠ 1 := by rintro rfl; simp at hs
  apply ((((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h)).sub
    (reg_analytic s hs.le))).congr
  filter_upwards [(open_half 1).mem_nhds (show s ∈ half 1 from hs)] with z hz
  exact (pole_identity hz).symm

/-- The shift set depends on this compact only. Positive real
displacement follows from the classical zero-free line. -/
theorem poles_on {K : Set ℂ} (hk : IsCompact K) :
    ∃ (t : Finset ℂ) (m : ℂ → ℕ) (H : ℂ → ℂ),
      (∀ a ∈ t, a.re < 1) ∧ AnalyticOnNhd ℂ H K ∧
      ∀ w : ℂ, 1 < w.re → zLog w = (w-1)⁻¹ -
        (H w + ∑ a ∈ t, (m a:ℂ)*(w-a)⁻¹) := by
  have hz := finite_zeros reg_entire (reg_ne (z:=1) le_rfl) hk
  obtain ⟨m,g,hg,hn,he⟩ := subtract_factors hz.toFinset reg_entire (reg_ne (z:=1) le_rfl)
  refine ⟨hz.toFinset,m,logDeriv g,fun a ha => ?_,fun w hw => ?_,fun w hw => ?_⟩
  · exact lt_of_not_ge fun h => reg_ne h (hz.mem_toFinset.mp ha).2
  · apply (hg.analyticAt w).deriv.div (hg.analyticAt w)
    apply hn
    by_cases h : zetaReg w = 0
    · exact Or.inr (hz.mem_toFinset.mpr ⟨hw,h⟩)
    · exact Or.inl h
  · rw [pole_identity hw,he w (reg_ne hw.le)]

end Degree
