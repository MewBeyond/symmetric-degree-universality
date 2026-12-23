import Degree.PowerSum

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def logCell (u : Pair) (s : ℂ) :=
  atom u.1 s ^ (u.2+2) / ((u.2+2:ℕ):ℂ)

def tailChar (E : Curve) (d : ℕ) (u : Pair) :=
  charE d (((u.2+2:ℕ):ℝ) * E.θ u.1)

def fullCell (E : Curve) (d : ℕ) (u : Pair) (s : ℂ) :=
  if E.Good u.1 then (tailChar E d u : ℂ) * logCell u s else 0

def driftCell (E : Curve) (u : Pair) (s : ℂ) :=
  if E.SS u.1 ∧ Even (u.2+2) then logCell u s else 0

def oddCell (E : Curve) (u : Pair) (s : ℂ) :=
  if E.SS u.1 ∧ ¬ Even (u.2+2) then logCell u s else 0

def ordCell (E : Curve) (d : ℕ) (u : Pair) (s : ℂ) :=
  if E.Ord u.1 then (tailChar E d u : ℂ) * logCell u s else 0

lemma cell_entire (u : Pair) : Differentiable ℂ (logCell u) :=
  ((atom_entire _).pow _).div_const _

lemma logCell_cost (u : Pair) (s : ℂ) : ‖logCell u s‖ ≤ ‖atom u.1 s‖^(u.2+2) := by
  rw [logCell,norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_self (by positivity) (by norm_cast; omega)

variable {E : Curve} {σ : ℝ} {s : ℂ}

lemma full_cost (E : Curve) (d : ℕ) (hσ : 0 ≤ σ) (hs : σ ≤ s.re) (u : Pair) :
    ‖fullCell E d u s‖ ≤ dim d * weakCost σ u := by
  unfold fullCell
  split
  next h =>
    rw [norm_mul,Complex.norm_real,norm_eq_abs]
    exact mul_le_mul (charE_bound _ _) ((logCell_cost _ _).trans
      (atom_weak h.1.two_le hσ hs _)) (norm_nonneg _) (dim_pos d).le
  next =>
    rw [norm_zero]
    exact mul_nonneg (dim_pos d).le (weak_nn _ _)

lemma drift_cost (E : Curve) (hσ : 0 ≤ σ) (hs : σ ≤ s.re) (u : Pair) :
    ‖driftCell E u s‖ ≤ weakCost σ u := by
  unfold driftCell
  split
  next h => exact (logCell_cost _ _).trans (atom_weak h.1.1.1.two_le hσ hs _)
  next => rw [norm_zero]; exact weak_nn _ _

lemma odd_cost (E : Curve) (hσ : 0 ≤ σ) (hs : σ ≤ s.re) (u : Pair) :
    ‖oddCell E u s‖ ≤ weakCost σ u := by
  unfold oddCell
  split
  next h => exact (logCell_cost _ _).trans (atom_weak h.1.1.1.two_le hσ hs _)
  next => rw [norm_zero]; exact weak_nn _ _

lemma ord_cost (E : Curve) (d : ℕ) (hσ : 5/6 < σ) (hs : σ ≤ s.re) (u : Pair) :
    ‖ordCell E d u s‖ ≤ strongCost σ u := by
  unfold ordCell
  split
  next h =>
    rw [norm_mul,Complex.norm_real,norm_eq_abs]
    exact (mul_le_mul (charE_inv (h.harmonic (show 0 < u.2+2 by omega)).1 d)
      (logCell_cost _ _) (norm_nonneg _) (by positivity)).trans (atom_strong h hσ hs _)
  next => rw [norm_zero]; exact strong_nn _ _

end Degree
