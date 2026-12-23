import Degree.Atom
import Mathlib.Analysis.PSeries

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def costSeq (a : ℝ) (n : ℕ) := log n * (n:ℝ)^(-a)

lemma cost_nonneg (a : ℝ) (n : ℕ) : 0 ≤ costSeq a n :=
  mul_nonneg (log_natCast_nonneg _) (rpow_nonneg (by positivity) _)

lemma cost_sum {a : ℝ} (ha : 1 < a) : Summable (costSeq a) := by
  let δ := (a-1)/2
  have hd : 0 < δ := by unfold δ; linarith
  have hu : Summable (fun n : ℕ => (n:ℝ)^(δ+(-a))) :=
    summable_nat_rpow.mpr (by unfold δ;linarith)
  refine Summable.of_nonneg_of_le (cost_nonneg a) (fun n => ?_) (hu.mul_right δ⁻¹)
  by_cases hn : n=0
  · simpa [hn,costSeq] using
      (mul_nonneg (rpow_nonneg (show (0:ℝ)≤(0:ℝ) by norm_num) (δ+(-a))) (inv_nonneg.mpr hd.le))
  unfold costSeq
  rw [rpow_add (by positivity : (0:ℝ)<n)]
  refine (mul_le_mul_of_nonneg_right (log_le_rpow_div (Nat.cast_nonneg _) hd)
    (rpow_nonneg (by positivity) _)).trans (le_of_eq ?_)
  ring

def eTerm (u : ℕ → ℂ) (s : ℂ) (n : ℕ) := u n * (log n : ℝ) * atom n s

lemma eTerm_bound {u : ℕ → ℂ} {n : ℕ} {s : ℂ} {d : ℝ} (hu : ‖u n‖ ≤ d) :
    ‖eTerm u s n‖ ≤ d * costSeq s.re n := by
  by_cases hn : n = 0
  · simp [hn, eTerm,costSeq]
  rw [eTerm, norm_mul,norm_mul,Complex.norm_of_nonneg (log_natCast_nonneg _),
    atom_norm (Nat.pos_of_ne_zero hn),mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (cost_nonneg _ _)

def anchorMass := ∑' n, costSeq 2 n

lemma anchorMass_nonneg : 0 ≤ anchorMass := tsum_nonneg (cost_nonneg _)

lemma anchor_bound {u : ℕ → ℂ} {d : ℝ} (hu : ∀ n, ‖u n‖ ≤ d)
    {c : ℂ} (he : HasSum (eTerm u 2) c) : ‖c‖ ≤ d * anchorMass := by
  have ht := (cost_sum (show (1:ℝ)<2 by norm_num)).mul_left d
  have hb (n : ℕ) : ‖eTerm u 2 n‖ ≤ d * costSeq 2 n := by
    simpa using eTerm_bound (s:=2) (hu n)
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb ht
  rw [← he.tsum_eq,anchorMass,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb ht)

end Degree
