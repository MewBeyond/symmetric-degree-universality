import Mathlib.NumberTheory.LSeries.Nonvanishing
import Degree.Deleted
import Degree.Normal

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

/-- Coefficients of an ordinary-prime angular test. -/
def angular (E : Curve) (f : ℝ → ℝ) (p : ℕ) : ℂ :=
  if E.Ord p then ((f (E.θ p):ℂ) * (log p:ℝ)) else 0

def zLog (s : ℂ) := -deriv riemannZeta s / riemannZeta s

/-- A column decomposes into a scalar zeta term and a regular remainder. -/
def Represents (E : Curve) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (half (3/4)) ∧
    ∀ s : ℂ, 1 < s.re →
      HasSum (fun p => angular E f p * atom p s) ((c:ℂ) * zLog s + H s)

def deleted (E : Curve) (v : ℕ → ℂ) (n : ℕ) (s : ℂ) :=
  if off E n then v n * atom n s else 0

variable {E : Curve} {v : ℕ → ℂ} {C : ℝ}

lemma deleted_normal (h : ThinSS E) (hc : 0 ≤ C)
    (hb : ∀ n, ‖v n‖ ≤ C * log n) : Normal (3/4) (deleted E v) := by
  intro σ _ hs _
  refine ⟨_,(off_sum h hs).mul_left C,fun n s hz _ => ?_⟩
  unfold deleted offCost
  split
  next ho =>
    rw [norm_mul,costSeq,← mul_assoc]
    exact mul_le_mul (hb n) (atom_at (zero_lt_one.trans ho.1.one_lt) hz)
      (norm_nonneg _) (mul_nonneg hc (log_natCast_nonneg _))
  next => simp

lemma Represents.restrict (h : ThinSS E) {f : ℝ → ℝ} {c : ℝ}
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (half (3/4)))
    (hc : 0 ≤ C) (hb : ∀ n, ‖v n‖ ≤ C * log n)
    (hp : ∀ n, ¬IsPrimePow n → v n = 0) (he : ∀ n, E.Ord n →
      v n = (f (E.θ n):ℂ) * (log n:ℝ))
    (hr : ∀ s : ℂ, 1 < s.re → HasSum (fun n => v n * atom n s)
      ((c:ℂ)*zLog s + g s)) : Represents E f c := by
  have ht := deleted_normal h hc hb
  refine ⟨fun s => g s - ∑' n, deleted E v n s,hg.sub (ht.hol (fun n => ?_)),?_⟩
  · unfold deleted
    by_cases ho : off E n
    · simp only [if_pos ho]
      exact (differentiableOn_const _).mul (atom_entire n).differentiableOn
    · simp only [if_neg ho]
      exact differentiableOn_const _
  intro s hs
  rw [← add_sub_assoc]
  refine ((hr s hs).sub (ht.sum (by linarith : 3/4 < s.re)).hasSum).congr_fun
    (fun n => ?_)
  by_cases ho : E.Ord n
  · simp [angular,deleted,off,ho,he n ho]
  by_cases ht : IsPrimePow n
  · simp [angular,deleted,off,ho,ht]
  · simp [angular,deleted,off,ho,ht,hp n ht]

end Degree
