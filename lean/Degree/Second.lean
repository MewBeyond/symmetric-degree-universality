import Degree.FirstSplit

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Angles

def angularTests (E : Curve) (a : ℕ) : Prop :=
  ∃ A > (0:ℝ), ∀ k : ℕ,
    Tests (goodBlock E k) E.θ (weight k)
      (4*a*2^(k/3)+2*2^(k/3)) (4*dy k 1) (A*logCost k^2*dy k (5/6))

lemma SmoothPrime.angular {E : Curve} (h : SmoothPrime E) (a : ℕ) : angularTests E a := by
  have hb : (1:ℝ) ≤ 4*a+2 := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  obtain ⟨A,ha,hA⟩ := h.tests hb
  refine ⟨A,ha,fun k => ?_⟩
  have hd : ((4*a*2^(k/3)+2*2^(k/3):ℕ):ℝ) ≤ (4*a+2)*dy k (1/3) := by
    push_cast
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left (dy_third k).1 (by positivity)
  have ht := hA (1/3) (by norm_num) (by norm_num) k _ hd
  rwa [show (1:ℝ)/2+1/3=5/6 by norm_num] at ht

lemma norm_add_sq {F : Type} [SeminormedAddCommGroup F] (a b : F) :
    ‖a+b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2,sq_nonneg (‖a‖-‖b‖)]

def budget (k : ℕ) (σ : ℝ) := logCost k^3 * dy k (5/6-σ)

lemma budget_pos (k : ℕ) (σ : ℝ) : 0 < budget k σ :=
  mul_pos (pow_pos (lc_pos _) _) (dy_pos k _)

def errors (k H : ℕ) (σ : ℝ) :=
  budget k σ ^ 2 + (logCost k ^ 3 * dy k (1-σ)) ^ 2/H

lemma errors_nn (k H : ℕ) (σ : ℝ) : 0 ≤ errors k H σ := by unfold errors; positivity

lemma root_cost {k H : ℕ} (hH : 0 < H) :
    (4*dy k 1)^2 / ((min H (2^(k/3)):ℕ):ℝ) ≤
    16*(dy k 1)^2/H + 32*(dy k (5/6))^2 := by
  rcases le_total H (2^(k/3)) with h|h
  · rw [min_eq_left h,mul_pow]
    nlinarith [sq_nonneg (dy k (5/6))]
  rw [min_eq_right h,Nat.cast_pow,Nat.cast_ofNat]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [div_le_iff₀ (by positivity), mul_pow,dy_pow,dy_pow]
  have ht := mul_le_mul_of_nonneg_left (dy_third k).2 (dy_pos k (5/6*↑(2:ℕ))).le
  rw [dy_mul] at ht
  push_cast at ht ⊢
  rw [show (5:ℝ)/6*2+1/3 = 1*2 by norm_num] at ht
  linarith

lemma far_cost {k H : ℕ} {A σ : ℝ} (hH : 0 < H) :
    16 * (64*dy k (-σ))^2 * (((k/3:ℕ):ℝ)+1)^2 *
      (4*(A*logCost k^2*dy k (5/6))^2+24*(4*dy k 1)^2/((min H (2^(k/3)):ℕ):ℝ)) ≤
    (2^16*(4*A^2+768)) * errors k H σ := by
  let x := dy k (5/6)
  let y := dy k 1
  let z := dy k (-σ)
  let t := logCost k
  have hp : 0 < t := lc_pos k
  have ht : 1 ≤ t := lc_ge k
  have hv : ((k/3:ℕ):ℝ)+1 ≤ t := by unfold t logCost;gcongr;omega
  have hj := root_cost (k:=k) hH
  rw [mul_div_assoc 24]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 2)
    (by positivity)) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj (by norm_num)))
    (by positivity) (by positivity)).trans ?_
  unfold errors budget
  rw [sub_eq_add_neg,sub_eq_add_neg,← dy_mul,← dy_mul]
  have hw : 1 ≤ t^4 := one_le_pow₀ ht
  have hz : 0 < z := dy_pos _ _
  change 16*(64*z)^2*t^2*(4*(A*t^2*x)^2+24*(16*y^2/H+32*x^2)) ≤
      (2^16*(4*A^2+768))*((t^3*(x*z))^2+(t^3*(y*z))^2/H)
  have hn : 0 < (H:ℝ) := by exact_mod_cast hH
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hw) (mul_nonneg hn.le (sq_nonneg x)),
    show 0 ≤ t^4*y^2 by positivity,show 0 ≤ A^2*t^4*y^2 by positivity]

end Degree
