import Degree.Translate

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Angles
open Real

variable {D M R : ℕ} {A Q : ℝ} {s : Finset ℕ} {x w : ℕ → ℝ}

lemma Tests.pair (h : Tests s x w D A Q) {i j : ℕ} (hi : i < M) (hj : j < M)
    (hr : R+2*M ≤ D) :
    |∑ p ∈ s, (w p * tri M (2*x p)*cos (2*R*x p))*cos (((i:ℝ)-j)*(2*x p))| ≤
      M*Q + if R ≤ 2*M then 2*A else 0 := by
  let u := R+j-i+(i-(R+j))
  let v := R+i-j+(j-(R+i))
  let f := fun r : ℕ => ∑ p ∈ s, w p * tri M (2*x p)*cos (2*r*x p)
  have hs : 2 * (∑ p ∈ s, (w p * tri M (2*x p)*cos (2*R*x p))*cos (((i:ℝ)-j)*(2*x p))) =
      f u + f v := by
    unfold f u v
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    linear_combination (w p*tri M (2*x p))*shift_cos i j R (x p)
  have hw := abs_add_le (f u) (f v)
  rw [← hs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hw
  have hb (r : ℕ) (hb' : r = u ∨ r = v) :
      |f r| ≤ M*Q + if R ≤ 2*M then 2*A else 0 := by
    refine (h.triangle (M:=M) (r:=r) (by unfold u v at hb';omega)).trans ?_
    have := h.base
    unfold u v at hb'
    split_ifs <;> first | omega | linarith
  linarith [hb u (.inl rfl),hb v (.inr rfl)]

theorem Tests.window (h : Tests s x w D A Q) (hm : 0 < M) (hr : R+2*M ≤ D) :
    |∑ p ∈ s, w p * W M (x p)*cos (2*R*x p)| ≤
      Q + if R ≤ 2*M then 2*A/M else 0 := by
  have hp : (0:ℝ)<M := by exact_mod_cast hm
  let f := fun i j p : ℕ => (w p * tri M (2*x p)*cos (2*R*x p))*cos (((i:ℝ)-j)*(2*x p))
  have he : (M:ℝ)^3 * (∑ p ∈ s, w p*W M (x p)*cos (2*R*x p)) =
      ∑ i ∈ range M, ∑ j ∈ range M, ∑ p ∈ s, f i j p := by
    rw [mul_sum, show (∑ i ∈ range M, ∑ j ∈ range M, ∑ p ∈ s, f i j p) =
        ∑ p ∈ s, ∑ i ∈ range M, ∑ j ∈ range M, f i j p by
      simp_rw [sum_comm (s:=range M) (t:=s)]]
    apply sum_congr rfl
    intro p _
    dsimp [f]
    rw [show (∑ i ∈ range M, ∑ j ∈ range M,
        w p * tri M (2*x p)*cos (2*R*x p)*cos (((i:ℝ)-j)*(2*x p))) =
        (w p * tri M (2*x p)*cos (2*R*x p))*tri M (2*x p) by
        simp only [tri_cos,mul_sum]]
    unfold W
    field_simp
  have hb : |∑ i ∈ range M, ∑ j ∈ range M, ∑ p ∈ s, f i j p| ≤
      ∑ _i ∈ range M, ∑ _j ∈ range M, (M*Q + if R ≤ 2*M then 2*A else 0) :=
    (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i hi =>
      (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j hj =>
        h.pair (mem_range.mp hi) (mem_range.mp hj) hr
  rw [← he,abs_mul,abs_of_pos (pow_pos hp _)] at hb
  simp only [sum_const,card_range,nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  refine hb.trans (le_of_eq ?_)
  split_ifs <;> field_simp
  ring

end Angles

end Degree
