import Degree.Piece

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- A translated interval can end inside a piece. -/
lemma pieces {f : ℕ → ℝ} {J : ℕ} (hj : 0 < J) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ r K : ℕ, K ≤ J → (∑ i ∈ range K, f (r+i)) ≤ B) (H r : ℕ) :
    (J:ℝ) * (∑ i ∈ range H, f (r+i)) ≤ (H + (J:ℝ)) * B := by
  induction H using Nat.strong_induction_on generalizing r with
  | h H ih =>
    have hp : (0:ℝ) ≤ J := by positivity
    rcases le_or_gt H J with le|lt
    · exact (mul_le_mul_of_nonneg_left (h _ _ le) hp).trans
        (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) H]) hb)
    have hv := ih (H-J) (by omega) (r+J)
    have ht : ((H-J:ℕ):ℝ) + J = H := by rw [Nat.cast_sub lt.le,sub_add_cancel]
    rw [ht] at hv
    conv_lhs => rhs; arg 1; rw [show H=J+(H-J) by omega]
    rw [sum_range_add, mul_add, add_comm (H:ℝ), add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (h r J le_rfl) hp) ?_
    simpa only [add_assoc] using hv

namespace Angles

open Real

theorem Tests.translated {D J H L : ℕ} {A Q B : ℝ} {s : Finset ℕ}
    {x w : ℕ → ℝ} {c : ℕ → ℂ} (h : Tests s x w D A Q)
    (a d : ℕ) (ha : 0 < a) (hJ : 0 < J) (hj : J ≤ H) (hd : 4*a*J+2*2^L ≤ D)
    (hc : ∀ p ∈ s, ‖c p‖*|sin (x p)|⁻¹ ≤ B*envelope w x L p) :
    (∑ i ∈ range H, ‖sample s x c (d+2*a*i)‖^2) ≤
      H * (16 * B^2 * ((L:ℝ)+1)^2 * (4*Q^2+24*A^2/J)) := by
  let b := 8*B^2*((L:ℝ)+1)^2*(4*J*Q^2 + 24*A^2)
  let f := fun i => ‖sample s x c (d+2*a*i)‖^2
  have h0 : 0 ≤ b := by dsimp [b]; positivity
  have hv (r K : ℕ) (hk : K ≤ J) : (∑ i ∈ range K, f (r+i)) ≤ b := by
    simpa only [f,b,mul_add, add_assoc] using h.piece a (d+2*a*r) ha hJ hd hc hk
  have ht := pieces hJ h0 hv H 0
  simp only [f, zero_add] at ht
  have hu : (J:ℝ) ≤ H := by exact_mod_cast hj
  have hp : (0:ℝ) < J := by exact_mod_cast hJ
  apply le_of_mul_le_mul_left _ hp
  refine ht.trans ((mul_le_mul_of_nonneg_right (show (H:ℝ)+J ≤ 2*H by linarith) h0).trans
    (le_of_eq ?_))
  unfold b
  field_simp
  ring

end Angles

end Degree
