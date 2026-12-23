import Degree.Character

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

/-- Phase multiplier of the first Fourier mode. -/
def carrier (x : ℝ) : ℂ := 1 - Complex.I * ↑(cos x / sin x)

lemma carrier_mul (x : ℝ) (h : sin x ≠ 0) :
    carrier x * (sin x : ℂ) = -Complex.I * cis x := by
  have ha : cis x = (cos x : ℂ) + (sin x : ℂ)*Complex.I := by
    rw [cis, Complex.exp_mul_I, Complex.ofReal_sin, Complex.ofReal_cos]
  rw [carrier, ha, Complex.ofReal_div]
  have hn : (sin x : ℂ) ≠ 0 := by exact_mod_cast h
  rw [sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hn]
  linear_combination (↑(sin x):ℂ) * Complex.I_sq

lemma norm_carrier {x : ℝ} (h : sin x ≠ 0) : ‖carrier x‖ = |sin x|⁻¹ := by
  apply mul_right_cancel₀ (abs_ne_zero.mpr h)
  rw [inv_mul_cancel₀ (abs_ne_zero.mpr h)]
  have ht := congrArg norm (carrier_mul x h)
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg,Complex.norm_I,norm_cis,
    mul_one] using ht

lemma carrier_ge_one {x : ℝ} (h : sin x ≠ 0) : 1 ≤ ‖carrier x‖ := by
  rw [norm_carrier h, one_le_inv₀ (abs_pos.mpr h)]
  exact abs_sin_le_one _

lemma tone_char {x : ℝ} (h : sin x ≠ 0) (d : ℕ) :
    (carrier x * cis (2*d*x)).re = charE d x := by
  apply mul_right_cancel₀ h
  rw [mul_comm (charE d x), charE_sin, show (carrier x * cis (2*d*x)).re * sin x =
    (carrier x * cis (2*d*x) * (sin x:ℂ)).re by simp only [Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]]
  rw [mul_right_comm, carrier_mul _ h, mul_assoc, ← cis_add]
  rw [show x+2*(d:ℝ)*x=dim d*x by unfold dim;ring]
  simp

lemma tone_split {x : ℝ} (h : sin x ≠ 0) (d a i : ℕ) :
    (charE (d+2*a*i) x:ℂ) =
    (carrier x * cis (2*d*x)/2) * cis (i*(4*a*x)) +
    (conj (carrier x * cis (2*d*x))/2) * cis (i*(-(4*a*x))) := by
  rw [← tone_char h]
  push_cast
  rw [show 2*((d:ℝ)+2*a*i)*x = 2*d*x + i*(4*a*x) by ring, cis_add,
    ← mul_assoc, mul_neg, cis_neg]
  have he := Complex.add_conj (carrier x * cis (2*d*x) * cis (i*(4*a*x)))
  rw [map_mul,Complex.ofReal_mul,Complex.ofReal_ofNat] at he
  linear_combination -(1/2:ℂ) * he

end Degree
