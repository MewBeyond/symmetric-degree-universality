import Degree.SegmentCost
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real MeasureTheory
open scoped Interval

def slot (t : ℝ) : ℂ := 1 + t * Complex.I

@[simp] lemma slot_re (t : ℝ) : (slot t).re = 1 := by simp [slot]
@[simp] lemma slot_im (t : ℝ) : (slot t).im = t := by simp [slot]

lemma continuous_slot : Continuous slot := by unfold slot; fun_prop

def gain (p : ℕ) (L : ℝ) := ∫ u in (0:ℝ)..L, atom p (u*Complex.I)

lemma gain_bound {p : ℕ} (hp : 2 ≤ p) (L : ℝ) : ‖gain p L‖ ≤ 2 / log p := by
  have hh : 0 < log p := log_pos (by norm_cast)
  have hc : -(log p:ℂ)*Complex.I ≠ 0 := mul_ne_zero
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hh.ne')) Complex.I_ne_zero
  have he (t : ℝ) : ‖Complex.exp (-(log p:ℂ)*Complex.I*t)‖ = 1 := by
    rw [Complex.norm_exp]
    generalize log (p:ℝ) = a
    simp
  unfold gain atom
  simp_rw [show ∀ t : ℝ, -(log p:ℂ)*(t*Complex.I) = -(log p:ℂ)*Complex.I*t
    from fun _ => by ring]
  rw [integral_exp_mul_complex hc,norm_div,norm_mul,Complex.norm_I,mul_one,
    norm_neg,Complex.norm_real,norm_of_nonneg hh.le]
  apply div_le_div_of_nonneg_right _ hh.le
  refine (norm_sub_le _ _).trans ?_
  rw [he,he]
  norm_num

def expansion (P : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ p ∈ P, c p * atom p (slot t)

lemma expansion_shift (P : Finset ℕ) (c : ℕ → ℂ) (t L : ℝ) :
    (∫ u in (0:ℝ)..L, expansion P c (t+u)) =
      expansion P (fun p => c p * gain p L) t := by
  have h (p : ℕ) : Continuous (fun u : ℝ => c p * atom p (slot (t+u))) :=
    continuous_const.mul ((atom_entire _).continuous.comp
      (continuous_slot.comp (continuous_const.add continuous_id)))
  unfold expansion
  rw [intervalIntegral.integral_finset_sum
    (f:=fun p u => c p * atom p (slot (t+u))) (fun p _ => (h p).intervalIntegrable _ _)]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [show ∀ u : ℝ, slot (t+u) = slot t + u*Complex.I from fun u => by
    simp [slot,add_mul,add_assoc],atom_add]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,gain]
  ring

lemma expansion_close {P : Finset ℕ} {c : ℕ → ℂ} {t L C : ℝ} (hL : 0 < L)
    {z : ℂ} (h : ∀ u ∈ Set.Icc t (t+L), ‖expansion P c u - z‖ ≤ C) :
    ‖expansion P (fun p => c p * gain p L) t - L • z‖ ≤ C * L := by
  have hi : Continuous (fun u : ℝ => expansion P c (t+u)) := by
    unfold expansion
    apply continuous_finset_sum
    exact fun p _ => continuous_const.mul ((atom_entire _).continuous.comp
      (continuous_slot.comp (continuous_const.add continuous_id)))
  rw [← expansion_shift,show L • z = ∫ _ in (0:ℝ)..L, z by
    rw [intervalIntegral.integral_const,sub_zero],← intervalIntegral.integral_sub
      (hi.intervalIntegrable _ _) intervalIntegrable_const]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const ?_)
    (by rw [sub_zero,abs_of_pos hL])
  intro u hu
  rw [Set.uIoc_of_le hL.le] at hu
  exact h _ ⟨by linarith [hu.1],by linarith [hu.2]⟩

end Degree
