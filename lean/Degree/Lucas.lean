import Mathlib.Data.Nat.Prime.Int
import Degree.Curve

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

/-- Lucas quotient of the two roots at power n+1. -/
def lucas (a : ℤ) (p n : ℕ) : ℤ :=
  (Nat.rec (motive := fun _ => ℤ × ℤ) (1,a)
    (fun _ v => (v.2, a*v.2 - p*v.1)) n).1

lemma lucas_zero (a : ℤ) (p : ℕ) : lucas a p 0 = 1 := rfl

lemma lucas_one (a : ℤ) (p : ℕ) : lucas a p 1 = a := rfl

lemma lucas_step (a : ℤ) (p n : ℕ) :
    lucas a p (n+2) = a * lucas a p (n+1) - p * lucas a p n := rfl

lemma lucas_nonzero {E : Curve} {p : ℕ} (ho : E.Ord p) (n : ℕ) :
    lucas (E.tr p) p n ≠ 0 := by
  suffices ¬ (p:ℤ) ∣ lucas (E.tr p) p n from fun h => this (h ▸ dvd_zero _)
  induction n with
  | zero => simpa [lucas_zero] using (Nat.prime_iff_prime_int.mp ho.1.1).not_dvd_one
  | succ n ih =>
    cases n with
    | zero => exact ho.unit
    | succ n =>
      rw [lucas_step]
      intro h
      have hd := dvd_add h (dvd_mul_right (p:ℤ) (lucas (E.tr p) p n))
      rw [sub_add_cancel] at hd
      exact ih (((Nat.prime_iff_prime_int.mp ho.1.1).dvd_or_dvd hd).resolve_left ho.unit)

lemma lucas_value {E : Curve} {p : ℕ} (h : E.Good p) (n : ℕ) :
    (lucas (E.tr p) p n : ℝ) * sin (E.θ p) =
      (√p)^n * sin (((n:ℝ)+1)*E.θ p) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucas_zero]
  | one =>
    simp only [lucas_one, h.trace, Nat.cast_one, one_add_one_eq_two, pow_one, sin_two_mul]
    ring
  | more n ih ih' =>
    rw [lucas_step]
    push_cast
    rw [sub_mul, mul_assoc, mul_assoc (p:ℝ), ih', ih, h.trace, pow_succ, pow_succ, pow_succ]
    push_cast
    let x := E.θ p
    have hx := two_mul_sin_mul_cos (((n:ℝ) + 1 + 1)*x) x
    rw [show ((n:ℝ)+1+1)*x-x=((n:ℝ)+1)*x by ring,
      show ((n:ℝ)+1+1)*x+x=((n:ℝ)+2+1)*x by ring] at hx
    change 2 * √p * cos x * ((√p)^n * √p * sin (((n:ℝ)+1+1)*x)) -
      p*((√p)^n*sin (((n:ℝ)+1)*x)) = (√p)^n*√p*√p*sin (((n:ℝ)+2+1)*x)
    linear_combination (√p)^n * (√p)^2 * hx +
      (√p)^n * sin (((n:ℝ)+1)*x) * Real.sq_sqrt (Nat.cast_nonneg p)

namespace Curve

variable {E : Curve} {p r : ℕ}

lemma Ord.harmonic (ho : E.Ord p) (hr : 0 < r) :
    sin (r*E.θ p) ≠ 0 ∧ |sin (r*E.θ p)|⁻¹ ≤ 2*(√p)^r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have h1 : (1:ℝ) ≤ |(lucas (E.tr p) p n : ℝ)| := by
    exact_mod_cast Int.one_le_abs (lucas_nonzero ho n)
  have hp := ho.1.pp
  have hu := congrArg abs (lucas_value ho.1 n)
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sqrt_nonneg _) _)] at hu
  have hlo : 1 ≤ |sin (E.θ p)| * (2*√p) := by
    rw [mul_comm, ← inv_le_iff_one_le_mul₀ (abs_pos.mpr ho.1.sine.ne')]
    exact ho.1.inv_sin
  have hl : 1 ≤ |sin (((n:ℝ)+1)*E.θ p)| * (2*(√p)^(n+1)) := by
    rw [pow_succ, show |sin (((n:ℝ)+1)*E.θ p)| * (2*((√p)^n*√p)) =
      (√p)^n * |sin (((n:ℝ)+1)*E.θ p)| * (2*√p) by ring, ← hu, mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h1 hlo
  push_cast
  have hn : sin (((n:ℝ)+1)*E.θ p) ≠ 0 := by
    intro hz
    rw [hz, abs_zero, zero_mul] at hl
    exact not_le_of_gt one_pos hl
  exact ⟨hn, (inv_le_iff_one_le_mul₀ (abs_pos.mpr hn)).mpr (by rw [mul_comm]; exact hl)⟩

lemma Ord.second (ho : E.Ord p) : |sin (2*E.θ p)|⁻¹ ≤ 2*√p := by
  have hD : (1:ℝ) ≤ E.disc p := by exact_mod_cast ho.1.disc_pos
  have ha : (1:ℝ) ≤ (E.tr p : ℝ)^2 := by
    have hz := Int.one_le_abs ho.2
    exact_mod_cast (by nlinarith [sq_abs (E.tr p)] : (1:ℤ) ≤ E.tr p ^ 2)
  have hb : (E.tr p : ℝ)^2 * E.disc p = (p:ℝ)^2 * 4 * sin (2*E.θ p)^2 := by
    rw [ho.1.disc_re, ho.1.trace, sin_two_mul, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hc : (E.disc p:ℝ) = 4*p - (E.tr p:ℝ)^2 := by rw [ho.1.hasse, ho.1.disc_re]
  have hp := ho.1.pp
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast ho.1.1.pos
  have he : (p:ℝ) ≤ (p:ℝ)^2*4*sin (2*E.θ p)^2 := by
    rw [← hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hD)]
  have hz : sin (2*E.θ p) ≠ 0 := by simpa using (ho.harmonic (by decide : 0 < 2)).1
  rw [inv_le_iff_one_le_mul₀ (abs_pos.mpr hz)]
  have hh : 1 ≤ (|sin (2*E.θ p)| * (2*√p))^2 := by
    rw [mul_pow,sq_abs,mul_pow,sq_sqrt hp.le]
    apply le_of_mul_le_mul_left _ hp
    linarith
  nlinarith [show 0 ≤ |sin (2*E.θ p)| * (2*√p) by positivity]

end Curve

end Degree
