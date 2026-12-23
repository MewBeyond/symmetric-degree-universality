import Degree.Norming

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Random

lemma squeeze_slope {f : ℝ → ℝ} {u B : ℝ} (hd : HasDerivAt f u 0)
    (hr : ∃ᶠ n : ℕ in atTop, f (lapse n) - f 0 ≤ |lapse n| * B)
    (hl : ∃ᶠ n : ℕ in atTop, f (-lapse n) - f 0 ≤ |-lapse n| * B) :
    |u| ≤ B := by
  have hp : Tendsto lapse atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lapse_zero,Eventually.of_forall fun n => (lapse_pos n).ne'⟩
  have hm : Tendsto (fun n => -lapse n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using lapse_zero.neg,
      Eventually.of_forall fun n => neg_ne_zero.mpr (lapse_pos n).ne'⟩
  have ht := hd.tendsto_slope_zero
  simp only [smul_eq_mul,zero_add] at ht
  rw [abs_le]
  constructor
  · by_contra! h
    obtain ⟨n,hn,hb⟩ := (hl.and_eventually ((ht.comp hm).eventually (gt_mem_nhds h))).exists
    simp only [Function.comp_apply,inv_neg,neg_mul] at hb
    rw [abs_neg,abs_of_pos (lapse_pos n)] at hn
    have he := (inv_mul_le_iff₀ (lapse_pos n)).mpr hn
    linarith
  · by_contra! h
    obtain ⟨n,hn,hb⟩ := (hr.and_eventually ((ht.comp hp).eventually (lt_mem_nhds h))).exists
    rw [abs_of_pos (lapse_pos n)] at hn
    exact not_lt_of_ge ((inv_mul_le_iff₀ (lapse_pos n)).mpr hn) hb

def flick (c : ℂ) (a : ℕ) (b : ℝ) (t : ℝ) := (c * cis (a*t)).re * b

lemma flick_deriv (c : ℂ) (a : ℕ) (b : ℝ) :
    HasDerivAt (flick c a b) (-c.im * a * b) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).const_mul (a:ℝ)
  have ht := ((h.cos.const_mul c.re).sub (h.sin.const_mul c.im)).mul_const b
  unfold flick
  simpa only [zero_mul,Pi.sub_apply,Complex.mul_re,cis_re,cis_im,mul_zero,Real.sin_zero,neg_zero,
    Real.cos_zero,mul_one,zero_sub,one_mul,neg_mul] using ht

end Random

end Degree
