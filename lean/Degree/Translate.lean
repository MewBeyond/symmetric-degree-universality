import Degree.Modulate

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Angles
open Real

variable {D : ℕ} {A Q : ℝ} {s : Finset ℕ} {x w : ℕ → ℝ}

/-- Character tests through the available frequency D. No estimate on
any translated degree interval is part of these tests. -/
structure Tests (s : Finset ℕ) (x w : ℕ → ℝ) (D : ℕ) (A Q : ℝ) : Prop where
  regular : ∀ p ∈ s, sin (x p) ≠ 0
  base : 0 ≤ A
  error : 0 ≤ Q
  bound : ∀ j ≤ D, |∑ p ∈ s, w p*charE j (x p)| ≤ Q + if j=0 then A else 0

lemma Tests.shift (h : Tests s x w D A Q) {j r : ℕ} (hj : j+r ≤ D) :
    |∑ p ∈ s, w p*charE j (x p)*cos (2*r*x p)| ≤
      Q + (if j=r then A else 0) + (if j+1=r then A else 0) := by
  have hs : 2 * (∑ p ∈ s, w p*charE j (x p)*cos (2*r*x p)) =
      (∑ p ∈ s, w p*charE (j+r) (x p)) + ∑ p ∈ s, w p*side j r (x p) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    linear_combination (w p)*(charE_modulate (h.regular p hp) j r)
  have b := abs_add_le (∑ p ∈ s, w p*charE (j+r) (x p)) (∑ p ∈ s, w p*side j r (x p))
  rw [← hs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  have hv := h.bound _ hj
  have ha := h.base
  by_cases hr : r ≤ j
  · simp only [side,if_pos hr] at b
    have hw := h.bound (j-r) (by omega)
    split_ifs at hv hw ⊢ <;> first | omega | linarith
  · simp only [side,if_neg hr,mul_neg,sum_neg_distrib,abs_neg] at b
    have hw := h.bound (r-j-1) (by omega)
    split_ifs at hv hw ⊢ <;> first | omega | linarith

lemma exact_cost (M r : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    (∑ j ∈ range M, ((if j=r then A else 0) + (if j+1=r then A else 0))) ≤
      if r ≤ M then 2*A else 0 := by
  rw [sum_add_distrib, sum_ite_eq']
  cases r with
  | zero => simp; split <;> linarith
  | succ r =>
    simp only [Nat.succ.injEq, sum_ite_eq', mem_range]
    split_ifs <;> first | omega | linarith

lemma Tests.triangle (h : Tests s x w D A Q) {M r : ℕ} (hm : M+r ≤ D) :
    |∑ p ∈ s, w p * tri M (2*x p)*cos (2*r*x p)| ≤
      M * Q + if r ≤ M then 2*A else 0 := by
  simp only [tri_char,mul_sum,sum_mul]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun j hj =>
    h.shift (j:=j) (r:=r) (by rw [mem_range] at hj; omega)).trans ?_
  simp only [add_assoc,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hc := exact_cost M r A h.base
  rw [sum_add_distrib] at hc
  exact add_le_add le_rfl hc

end Angles

end Degree
