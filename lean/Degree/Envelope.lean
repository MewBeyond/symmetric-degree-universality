import Degree.Tests
import Degree.Pieces
import Degree.Edge

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real Angles

lemma field_sum {E : Curve} {k : ℕ} {Q : ℝ}
    (ht : Tests (goodBlock E k) E.θ (weight k) (2*2^(k/3)) (4*dy k 1) Q) :
    (∑ p ∈ goodBlock E k, envelope (weight k) E.θ (k/3) p) ≤
      logCost k * Q + 16*dy k 1 := by
  have hw (i : ℕ) (hi : i ∈ range (k/3+1)) :
      (∑ p ∈ goodBlock E k, weight k p*W (2^i) (E.θ p)) ≤
        Q + 8*dy k 1*((1/2:ℝ)^i) := by
    have hd : 0+2*2^i ≤ 2*2^(k/3) := by
      rw [zero_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_of_lt_succ (mem_range.mp hi)))
    have hb := ht.window (M:=2^i) (R:=0) (by positivity) hd
    simp only [Nat.cast_zero,mul_zero,zero_mul, cos_zero,mul_one, Nat.zero_le, if_true,
      Nat.cast_pow,Nat.cast_ofNat] at hb
    refine ((le_abs_self _).trans hb).trans (le_of_eq ?_)
    rw [div_pow,one_pow]
    ring
  simp only [envelope,fieldW,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum hw).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ ht.error
    unfold logCost
    exact_mod_cast (by omega : k/3+1 ≤ k+1)
  · have h : (∑ i ∈ range (k/3+1), (1/2:ℝ)^i) ≤ 2 := by
      linarith [geom_sum_mul (1/2:ℝ) (k/3+1), pow_nonneg
        (by norm_num : (0:ℝ) ≤ 1/2) (k/3+1)]
    exact le_trans (mul_le_mul_of_nonneg_left h (by have := dy_pos k 1;positivity))
      (le_of_eq (by ring))

lemma SmoothPrime.field {E : Curve} (h : SmoothPrime E) :
    ∃ B > (0:ℝ), ∀ k : ℕ, (∑ p ∈ goodBlock E k,
      envelope (weight k) E.θ (k/3) p) ≤ B*dy k 1 := by
  obtain ⟨A,ha,ht⟩ := h.tests (show (1:ℝ)≤2 by norm_num)
  obtain ⟨D,hd,hD⟩ := dy_bounded (show (1:ℝ)/2+1/3 < 1 by norm_num) 3
  refine ⟨A*D+16,by positivity,fun k => ?_⟩
  have hv : ((2*2^(k/3):ℕ):ℝ) ≤ 2*dy k (1/3) := by
    push_cast; exact mul_le_mul_of_nonneg_left (dy_third _).1 (by norm_num)
  refine (field_sum (ht (1/3) (by norm_num) (by norm_num) k _ hv)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hD k) ha.le]

lemma env_pos (E : Curve) (p k : ℕ) :
    0 ≤ envelope (weight k) E.θ (k/3) p :=
  mul_nonneg (weight_nonneg _ _) (fieldW_nonneg _ _)

def MassInv (E : Curve) : Prop :=
  ∃ B > (0:ℝ), ∀ k : ℕ, (∑ p ∈ ordBlock E k,
    weight k p * |sin (E.θ p)|⁻¹) ≤ B*dy k 1

theorem SmoothPrime.mass {E : Curve} (h : SmoothPrime E) (C : CM.Points E) : MassInv E := by
  obtain ⟨B,hb,hB⟩ := h.field
  have hc := C.positive
  refine ⟨24576*C.cost+64*B,by positivity,fun k => ?_⟩
  rw [← sum_filter_add_sum_filter_not _ (CM.nearEdge E k),add_mul]
  refine add_le_add ?_ ?_
  · exact (sum_le_sum fun p _ => mul_le_of_le_one_left (by positivity) (weight_le k p)).trans
      ((C.close k).trans (mul_le_mul_of_nonneg_left (dy_mono _ (by norm_num)) (by positivity)))
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB k) (by norm_num : (0:ℝ)≤64))
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (Subset.trans (filter_subset (fun p => ¬CM.nearEdge E k p) _) (ord_subset k))
        (fun p _ _ => mul_nonneg (by norm_num) (env_pos E p k)))
    apply sum_le_sum
    intro p hp
    unfold envelope
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (W_cover _ (not_lt.mp (mem_filter.mp hp).2))
      (weight_nonneg _ _)

end Degree
