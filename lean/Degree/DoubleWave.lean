import Degree.Direction

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Boundary

variable {E : Curve}

lemma zero_mode {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (if x + 2*y = 0 then (1:ℂ) else 0) =
    (if y = 0 then 1 else 0) * (if x = 0 then 1 else 0) := by
  have eq : x + 2*y = 0 ↔ y = 0 ∧ x = 0 := by
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨rfl,rfl⟩
      norm_num
  simp only [eq]
  by_cases h : x = 0 <;> simp [h]

lemma term_shift (E : Curve) (t x : ℝ) (p : ℕ) :
    term E (t+x) p = term E t p * oscillate x p := by
  by_cases ho : E.Ord p
  · simp only [term,if_pos ho,slot_atom,unit_add,mul_assoc]
  · simp [term,ho]

theorem single_wave (h : ThinSS E) (u : Direction) {t : ℝ} (ht : 0 ≤ t) :
    Pulse (fun p => term E t p * u.wave p)
      (u.leading * if t = 0 then 1 else 0) := by
  have hh := ((ordinary_pulse h t).mul (conj u.w)).add
    ((ordinary_pulse h (t+2*u.t)).mul u.w)
  rw [zero_mode ht u.nn,← mul_assoc,← add_mul] at hh
  convert hh using 1
  funext p
  rw [Direction.wave,term_shift]
  ring

lemma two_waves (h : ThinSS E) (u v : Direction) :
    Pulse (fun p => term E 0 p * u.wave p * v.wave p) (u.leading*v.leading) := by
  have hh := ((single_wave h v (le_refl 0)).mul (conj u.w)).add
    ((single_wave h v (show 0 ≤ 0+2*u.t by linarith [u.nn])).mul u.w)
  rw [zero_mode le_rfl u.nn,if_pos rfl,mul_one,mul_one] at hh
  convert hh using 1
  · funext p
    rw [Direction.wave,term_shift]
    ring
  · unfold Direction.leading
    ring

def pairCost (E : Curve) (u v : Direction) (p : ℕ) :=
  if E.Ord p then (p:ℝ)⁻¹ * u.projection p * v.projection p else 0

lemma pair_nn (E : Curve) (u v : Direction) (p : ℕ) : 0 ≤ pairCost E u v p := by
  unfold pairCost Direction.projection
  split <;> positivity

/-- No two real evaluation directions can jointly damp all the ordinary
prime waves to an absolutely summable sequence. -/
theorem divergent (h : ThinSS E) (u v : Direction) :
    ¬ Summable (pairCost E u v) := by
  intro hs
  apply mul_ne_zero u.leading_ne v.leading_ne
  apply (two_waves h u v).force
  apply Summable.of_norm_bounded (hs.mul_left 4)
  intro p
  by_cases ho : E.Ord p
  · simp only [pairCost,term,if_pos ho,norm_mul,u.wave_size,v.wave_size]
    rw [atom_norm ho.1.1.pos,slot_re,Real.rpow_neg_one]
    exact le_of_eq (by ring)
  · simp [pairCost,term,ho]

end Boundary

end Degree
