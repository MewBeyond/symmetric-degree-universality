import Degree.Window
import Degree.Cover

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Angles

open Real

def testSum (s : Finset ℕ) (w x : ℕ → ℝ) (a M i j : ℕ) : ℝ :=
  ∑ p ∈ s, w p*W M (x p)*cos (((i:ℝ)-j)*(4*a*x p))

variable {D M J a : ℕ} {A Q : ℝ} {s : Finset ℕ} {x w : ℕ → ℝ}

lemma Tests.line (h : Tests s x w D A Q) (hm : 0 < M) (ha : 0 < a)
    (hd : 4*a*J+2*M ≤ D) {i j : ℕ} (hi : i < 2*J) (hj : j < 2*J) :
    (testSum s w x a M i j)^2 ≤ 2*Q^2 +
      if i ∈ Icc (j-M) (j+M) then 2*(2*A/M)^2 else 0 := by
  let r := (i-j)+(j-i)
  have hr : r < 2*J := by unfold r;omega
  have hu : 2*a*r + 2*M ≤ D := by
    have hv : 2*a*r ≤ 2*a*(2*J) := Nat.mul_le_mul_left _ hr.le
    rw [show 2*a*(2*J)=4*a*J by ring] at hv
    omega
  have he : |testSum s w x a M i j| ≤ Q + if 2*a*r ≤ 2*M then 2*A/M else 0 := by
    refine le_trans (le_of_eq ?_) (h.window hm hu)
    unfold testSum
    congr 1
    apply sum_congr rfl
    intro p _
    congr 1
    push_cast
    convert gap_cos i j (2*a*x p) using 2 <;> dsimp only [r] <;> ring
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
  have hw : 2*r ≤ 2*a*r := by nlinarith [Nat.mul_le_mul_right r ha]
  simp only [mem_Icc]
  unfold r at *
  split_ifs <;> first | omega | nlinarith [sq_nonneg (Q-2*A/M)]

lemma slice_cost (M J j : ℕ) (A Q : ℝ) (hm : 0 < M) :
    (∑ i ∈ range (2*J), (2*Q^2 +
      if i ∈ Icc (j-M) (j+M) then 2*(2*A/M)^2 else 0)) ≤ 4*J*Q^2 + 24*A^2 := by
  rw [sum_add_distrib, ← sum_filter]
  let T := (range (2*J)).filter fun i => i ∈ Icc (j-M) (j+M)
  have hn : (#T : ℝ) ≤ 3*M := by
    have hk : #T ≤ #(Icc (j-M) (j+M)) :=
      card_le_card (fun _ h => (mem_filter.mp h).2)
    rw [Nat.card_Icc] at hk
    exact_mod_cast (by omega : #T ≤ 3*M)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  refine add_le_add (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
  have hp : (0:ℝ) < M := by linarith
  field_simp
  nlinarith [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hm')]

theorem Tests.row (h : Tests s x w D A Q) (hm : 0 < M) (ha : 0 < a)
    (hd : 4*a*J+2*M ≤ D) {j : ℕ} (hj : j < 2*J) :
    (∑ i ∈ range (2*J), (testSum s w x a M i j)^2) ≤ 4*J*Q^2 + 24*A^2 :=
  (sum_le_sum fun _ hi => h.line hm ha hd (mem_range.mp hi) hj).trans (slice_cost M J j A Q hm)

end Angles

end Degree
