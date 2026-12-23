import Degree.Spectrum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory

def line (f : ℂ → ℂ) (a : ℝ) (t : ℝ) := f (a + t * Complex.I)

def window (t : ℝ) : ℝ := (1+t^2)⁻¹

lemma window_pos (t : ℝ) : 0 < window t := by unfold window; positivity

lemma window_int : Integrable window := integrable_inv_one_add_sq

lemma window_lim : Tendsto window atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (f:=fun x : ℝ => x^2) (g:=fun x => 1+x^2)
    (fun _ => le_add_of_nonneg_left zero_le_one) (tendsto_pow_atTop (by decide)))

lemma line_int {f : ℂ → ℂ} {a B : ℝ} (h : Continuous (line f a))
    (hb : ∀ t, ‖line f a t‖ ≤ B*window t) : Integrable (line f a) :=
  (window_int.const_mul B).mono' h.aestronglyMeasurable (Eventually.of_forall hb)

lemma line_cost {f : ℂ → ℂ} {a B : ℝ}
    (hb : ∀ t, ‖line f a t‖ ≤ B*window t) :
    ‖∫ t, line f a t‖ ≤ B * ∫ t, window t := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (window_int.const_mul B) (Eventually.of_forall hb)

/-- A pole-free strip shift, with a real integrable vertical envelope. -/
theorem move_line {f : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z)
    (hc : ∀ x ∈ Set.Icc a b, ∀ t : ℝ, ‖line f x t‖ ≤ C*window t) :
    (∫ t : ℝ, line f b t) = ∫ t : ℝ, line f a t := by
  let edge := fun t : ℝ => ∫ x : ℝ in a..b, f (x + t*Complex.I)
  let seg := fun (x T : ℝ) => ∫ t : ℝ in -T..T, line f x t
  have hh (T : ℝ) : edge (-T) - edge T + Complex.I * seg b T - Complex.I * seg a T = 0 := by
    have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a:ℂ)+ ↑(-T)*Complex.I) ((b:ℂ)+T*Complex.I)
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero,add_zero,zero_add, Set.uIcc_of_le hab,
      smul_eq_mul] at he
    exact he (fun z hz => (hf z hz.1.1 hz.1.2).differentiableWithinAt)
  have decay (t : ℝ) : ‖edge t‖ ≤ C*window t*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    exact hc _ ⟨hx.1.le,hx.2⟩ t
  have lim : Tendsto (fun t => C*window t*|b-a|) atTop (𝓝 0) := by
    simpa using (window_lim.const_mul C).mul_const |b-a|
  have bottom : Tendsto (fun t => edge (-t)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by simpa [window] using decay (-t)) lim
  have side (x : ℝ) (hx : x ∈ Set.Icc a b) :
      Tendsto (seg x) atTop (𝓝 (∫ t, line f x t)) := by
    refine intervalIntegral_tendsto_integral (line_int ?_ (hc x hx))
      tendsto_neg_atTop_atBot tendsto_id
    rw [continuous_iff_continuousAt]
    intro t
    unfold line
    exact (hf ((x:ℂ)+t*Complex.I) (by simpa using hx.1) (by simpa using hx.2)).continuousAt.comp
      (f:=fun u : ℝ => (x:ℂ)+u*Complex.I) (by fun_prop)
  have hu := ((bottom.sub (squeeze_zero_norm decay lim)).add
    ((side b ⟨hab,le_rfl⟩).const_mul Complex.I)).sub ((side a ⟨le_rfl,hab⟩).const_mul Complex.I)
  have ht := tendsto_nhds_unique hu (tendsto_const_nhds.congr' (Eventually.of_forall
    (fun t => (hh t).symm)))
  simp only [sub_self,zero_add,sub_eq_zero] at ht
  exact mul_left_cancel₀ Complex.I_ne_zero ht

end Degree
