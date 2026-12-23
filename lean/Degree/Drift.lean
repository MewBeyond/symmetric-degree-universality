import Degree.CellSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
variable {E : Curve} {s : ℂ} {p : ℕ}

lemma atom_small (hp : 2 ≤ p) (hs : 0 < s.re) : ‖atom p s‖ < 1 := by
  rw [atom_norm (by omega : 0 < p)]
  exact rpow_lt_one_of_one_lt_of_neg (by norm_cast) (by linarith)

theorem drift_local (hp : E.SS p) (hs : 0 < s.re) :
    HasSum (fun n => driftCell E (p,n) s) (-Complex.log (1 - atom p s ^ 2)/2) := by
  have ht : ‖atom p s ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (atom_small hp.1.1.two_le hs) (by decide)
  have he := (Complex.hasSum_taylorSeries_neg_log ht).div_const 2
  have he' : HasSum (fun k : ℕ => (atom p s^2)^(k+1)/((k+1:ℕ):ℂ)/2)
      (-Complex.log (1-atom p s ^ 2)/2) := (hasSum_nat_add_iff (f:=fun k : ℕ => (atom p s^2)^k/(k:ℂ)/2) 1).mpr (by simpa using he)
  rw [← add_zero (-Complex.log _ / _)]
  apply HasSum.even_add_odd
  · refine he'.congr_fun (fun k => ?_)
    have hk : Even (2*k+2) := by exact ⟨k+1,by omega⟩
    simp only [driftCell,hp,hk,and_self,↓reduceIte,logCell]
    rw [← pow_mul,show 2*(k+1) = 2*k+2 by omega]
    push_cast
    rw [div_div]
    ring_nf
  · have hx (k : ℕ) : ¬ Even (2*k+1+2) := Nat.not_even_iff_odd.mpr ⟨k+1,by omega⟩
    simp [driftCell,hx,hasSum_zero]

theorem drift_formula (E : Curve) (hs : 1/2 < s.re) :
    drift E s = ∑' p : ℕ, if E.SS p then -Complex.log (1 - atom p s ^ 2)/2 else 0 := by
  rw [drift,((drift_normal E).sum hs).tsum_prod]
  refine tsum_congr fun p => ?_
  by_cases h : E.SS p
  · rw [if_pos h]
    exact (drift_local h (by linarith : 0 < s.re)).tsum_eq
  · simp [driftCell,h]

/-- Only the positivity statement needs existence of a supersingular prime. -/
def HasSpike (E : Curve) := ∃ p, E.SS p

lemma cell_real (u : Pair) (a : ℝ) : 0 < (logCell u a).re := by
  have he : atom u.1 a = (exp (-log u.1 * a) : ℝ) := by
    simp [atom,Complex.ofReal_exp]
  rw [logCell,he,← Complex.ofReal_pow,← Complex.ofReal_natCast,
    ← Complex.ofReal_div,Complex.ofReal_re]
  positivity

theorem drift_pos (h : HasSpike E) {a : ℝ} (ha : 1/2 < a) : 0 < (drift E a).re := by
  have hs := (drift_normal E).sum (z := (a:ℂ)) ha
  rw [drift,Complex.re_tsum hs]
  obtain ⟨p,hp⟩ := h
  apply (hs.map Complex.reCLM Complex.continuous_re).tsum_pos _ (p,0)
  · simpa [driftCell,hp] using cell_real (p,0) a
  · intro u
    change 0 ≤ (driftCell E u a).re
    rw [driftCell]
    split
    · exact (cell_real _ _).le
    · simp

end Degree
