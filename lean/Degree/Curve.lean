import Degree.Character

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

/-- Arithmetic data of a fixed curve. At a removed prime the angle field is not used. -/
structure Curve where
  conductor : ℕ
  conductor_pos : 0 < conductor
  tr : ℕ → ℤ
  θ : ℕ → ℝ
  angle : ∀ p : ℕ, p.Prime → ¬ p ∣ 6 * conductor →
    0 < θ p ∧ θ p < π ∧ (tr p : ℝ) = 2 * √p * cos (θ p)

namespace Curve

def Good (E : Curve) (p : ℕ) : Prop := p.Prime ∧ ¬ p ∣ 6 * E.conductor

def Ord (E : Curve) (p : ℕ) : Prop := E.Good p ∧ E.tr p ≠ 0

def SS (E : Curve) (p : ℕ) : Prop := E.Good p ∧ E.tr p = 0

def disc (E : Curve) (p : ℕ) : ℕ := 4*p - (E.tr p).natAbs ^ 2

variable {E : Curve} {p : ℕ}

lemma Good.large (h : E.Good p) : 5 ≤ p := by
  have hp := h.1.two_le
  by_contra ht
  apply h.2
  apply dvd_mul_of_dvd_left
  interval_cases p <;> norm_num
  exact False.elim ((by decide : ¬ Nat.Prime 4) h.1)

lemma Good.pp (h : E.Good p) : (0:ℝ) < p := by exact_mod_cast h.1.pos

lemma Good.sine (h : E.Good p) : 0 < sin (E.θ p) :=
  sin_pos_of_pos_of_lt_pi (E.angle p h.1 h.2).1 (E.angle p h.1 h.2).2.1

lemma Good.trace (h : E.Good p) : (E.tr p : ℝ) = 2 * √p * cos (E.θ p) :=
  (E.angle p h.1 h.2).2.2

lemma Good.hasse (h : E.Good p) :
    4*(p:ℝ) - (E.tr p : ℝ)^2 = 4*p * sin (E.θ p)^2 := by
  rw [h.trace, mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
  linear_combination -4 * (p : ℝ) * sin_sq_add_cos_sq (E.θ p)

lemma abs_trace (E : Curve) (p : ℕ) : ((E.tr p).natAbs : ℝ) = |(E.tr p : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma Good.lt (h : E.Good p) : (E.tr p).natAbs^2 < 4*p := by
  have ht : (E.tr p : ℝ)^2 < 4 * p := by
    rw [← sub_pos, h.hasse]
    exact mul_pos (by have := h.pp; positivity) (pow_pos h.sine _)
  rw [← sq_abs, ← E.abs_trace] at ht
  exact_mod_cast ht

lemma Good.disc_pos (h : E.Good p) : 0 < E.disc p := Nat.sub_pos_of_lt h.lt

lemma Good.disc_re (h : E.Good p) :
    (E.disc p : ℝ) = 4*p*sin (E.θ p)^2 := by
  rw [disc, Nat.cast_sub h.lt.le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    E.abs_trace, sq_abs, h.hasse]

lemma Ord.unit (h : E.Ord p) : ¬ (p:ℤ) ∣ E.tr p := by
  intro hdiv
  have hp := h.1.large
  have hu : p ∣ (E.tr p).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr h.2) hu
  nlinarith [h.1.lt]

lemma Good.inv_sin (h : E.Good p) : |sin (E.θ p)|⁻¹ ≤ 2*√p := by
  have hj : (1:ℝ) ≤ E.disc p := by exact_mod_cast h.disc_pos
  rw [h.disc_re] at hj
  rw [abs_of_pos h.sine, inv_le_iff_one_le_mul₀ h.sine]
  have hu : 1 ≤ (sin (E.θ p) * (2 * √p)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    linarith
  nlinarith [mul_pos h.sine (show 0 < 2 * √(p:ℝ) by have := h.pp; positivity)]

lemma SS.angle (h : E.SS p) : E.θ p = π / 2 := by
  have ht := h.1.trace
  rw [h.2, Int.cast_zero] at ht
  have hz := (mul_eq_zero.mp ht.symm).resolve_left (by have := h.1.pp; positivity)
  apply injOn_cos ⟨(E.angle p h.1.1 h.1.2).1.le,(E.angle p h.1.1 h.1.2).2.1.le⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  simpa using hz

end Curve

end Degree
