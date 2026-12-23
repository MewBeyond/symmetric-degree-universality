import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-! The character index is the *half*-degree, including index zero
for algebraic identities. Trigonometric values here are real. -/

open Real

def dim (d : ℕ) : ℝ := 2 * d + 1

lemma dim_ge (d : ℕ) : 1 ≤ dim d := by unfold dim; linarith [Nat.cast_nonneg (α := ℝ) d]

lemma dim_pos (d : ℕ) : 0 < dim d := lt_of_lt_of_le one_pos (dim_ge d)

def charE (d : ℕ) (x : ℝ) : ℝ := 1 + 2 * ∑ j ∈ range d, cos (2 * (j + (1 : ℝ)) * x)

@[simp] lemma charE_zero (x : ℝ) : charE 0 x = 1 := by simp [charE]

lemma charE_succ (d : ℕ) (x : ℝ) :
    charE (d+1) x = charE d x + 2 * cos (2 * (d + (1 : ℝ)) * x) := by
  simp only [charE, sum_range_succ]
  ring

lemma charE_bound (d : ℕ) (x : ℝ) : |charE d x| ≤ dim d := by
  induction d with
  | zero => simp [dim]
  | succ d ih =>
    rw [charE_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold dim at *
    push_cast
    linarith [abs_cos_le_one (2 * ((d : ℝ) + 1) * x)]

lemma charE_sin (d : ℕ) (x : ℝ) :
    sin x * charE d x = sin (dim d * x) := by
  induction d with
  | zero => simp [dim]
  | succ d ih =>
    rw [charE_succ, mul_add, ih, ← mul_assoc, mul_comm (sin x) 2, two_mul_sin_mul_cos]
    unfold dim
    push_cast
    rw [show x - 2 * ((d : ℝ) + 1) * x = - ((2 * (d:ℝ) + 1) * x) by ring, sin_neg,
      show x + 2 * ((d:ℝ) + 1) * x = (2 * ((d:ℝ)+1)+1)*x by ring]
    ring

lemma charE_inv {x : ℝ} (h : sin x ≠ 0) (d : ℕ) : |charE d x| ≤ |sin x|⁻¹ := by
  rw [← mul_one (|sin x|⁻¹), le_inv_mul_iff₀ (abs_pos.mpr h)]
  rw [← abs_mul, charE_sin]
  exact abs_sin_le_one _

def cis (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

@[simp] lemma cis_zero : cis 0 = 1 := by simp [cis]

@[simp] lemma norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma cis_ne (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _

@[simp] lemma cis_re (x : ℝ) : (cis x).re = cos x := Complex.exp_ofReal_mul_I_re _

@[simp] lemma cis_im (x : ℝ) : (cis x).im = sin x := Complex.exp_ofReal_mul_I_im _

lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma cis_neg (x : ℝ) : cis (-x) = conj (cis x) := by
  apply Complex.ext <;> simp

lemma cis_inv (x : ℝ) : cis (-x) = (cis x)⁻¹ := by
  simp only [cis, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

lemma cis_sub (x y : ℝ) : cis (x-y) = cis x * conj (cis y) := by
  rw [sub_eq_add_neg, cis_add, cis_neg]

lemma cis_pow (x : ℝ) (n : ℕ) : cis x ^ n = cis (n * x) := by
  simp only [cis, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

lemma cis_zpow (x : ℝ) (n : ℤ) : cis x ^ n = cis (n * x) := by
  simp only [cis, ← Complex.exp_int_mul, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]

end Degree
