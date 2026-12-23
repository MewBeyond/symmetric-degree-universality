import Mathlib.Analysis.PSeries
import Degree.Normal
import Degree.Lucas
import Degree.Supersingular

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-! Here n indexes the harmonic of order n+2. -/
open Real

abbrev Pair := ℕ × ℕ

def weakCost (σ : ℝ) (u : Pair) :=
  (u.1:ℝ)^(-2*σ) * ((2:ℝ)^(-σ))^u.2

def strongCost (σ : ℝ) (u : Pair) :=
  if u.2 = 0 then 2*(u.1:ℝ)^(1/2 - 2*σ) else
    2*(u.1:ℝ)^(3*(1/2 - σ)) * ((2:ℝ)^(1/2 - σ))^(u.2-1)

lemma grid_sum {g h : ℕ → ℝ} (hg : Summable g) (hh : Summable h) :
    Summable fun u : Pair => g u.1 * h u.2 := by
  exact (Summable.mul_norm (f:=g) (g:=h) hg.norm hh.norm).of_norm

lemma weak_nn (σ : ℝ) (u : Pair) : 0 ≤ weakCost σ u := by unfold weakCost; positivity

lemma weak_sum {σ : ℝ} (hσ : 1/2 < σ) : Summable (weakCost σ) :=
  grid_sum (summable_nat_rpow.mpr (by linarith : -2*σ < -1))
    (summable_geometric_of_lt_one (by positivity)
      (rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (by linarith)))

lemma strong_nn (σ : ℝ) (u : Pair) : 0 ≤ strongCost σ u := by
  unfold strongCost
  split <;> positivity

end Degree
