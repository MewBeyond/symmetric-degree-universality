import Degree.Triangle

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

/-- A modulated character splits into two characters with a possible sign.
This identity also holds at the removable angles. -/
def side (j r : ℕ) (x : ℝ) : ℝ :=
  if r ≤ j then charE (j-r) x else -charE (r-j-1) x

lemma charE_modulate {x : ℝ} (hx : sin x ≠ 0) (j r : ℕ) :
    2*charE j x*cos (2*r*x) = charE (j+r) x + side j r x := by
  apply mul_left_cancel₀ hx
  rw [show sin x * (2*charE j x*cos (2*r*x)) =
    2*(sin x*charE j x)*cos (2*r*x) by ring, charE_sin, two_mul_sin_mul_cos,
    mul_add, charE_sin, show dim j*x+2*r*x=dim (j+r)*x by unfold dim; push_cast; ring]
  rw [add_comm]
  congr 1
  unfold side
  split_ifs with h
  · rw [charE_sin]
    unfold dim
    rw [Nat.cast_sub h]
    ring_nf
  · rw [mul_neg, charE_sin, ← sin_neg]
    unfold dim
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring_nf

lemma gap_cos (i j : ℕ) (x : ℝ) :
    cos (2*((i:ℝ)-j)*x) = cos (2*((i-j+(j-i):ℕ):ℝ)*x) := by
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      ← neg_sub (i:ℝ) j, mul_neg,neg_mul,cos_neg]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

lemma shift_cos (i j R : ℕ) (x : ℝ) :
    2*cos (2*R*x)*cos (((i:ℝ)-j)*(2*x)) =
    cos (2*(((R+j-i)+(i-(R+j)):ℕ):ℝ)*x)+cos (2*(((R+i-j)+(j-(R+i)):ℕ):ℝ)*x) := by
  rw [← gap_cos (R+j), ← gap_cos (R+i), two_mul_cos_mul_cos]
  push_cast
  ring_nf

/-- The fourth-power angular majorant. -/
def W (M : ℕ) (x : ℝ) : ℝ := tri M (2*x)^2 / (M:ℝ)^3

lemma W_nonneg (M : ℕ) (x : ℝ) : 0 ≤ W M x := by unfold W; positivity

@[simp] lemma W_one (x : ℝ) : W 1 x = 1 := by simp [W,tri]

lemma W_sin (M : ℕ) {x : ℝ} (h : sin x ≠ 0) :
    W M x = (M : ℝ) * (sin (M*x) / (M*sin x))^4 := by
  by_cases hM : M = 0
  · simp [hM,W]
  have h' : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  unfold W
  rw [show (4:ℕ) = 2*2 from rfl,div_pow,pow_mul,← tri_sine]
  field_simp
  ring

end Degree
