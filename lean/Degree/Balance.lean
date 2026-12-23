import Degree.Block

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- The exponent governing the two complementary degree ranges. -/
def splitAt (β : ℝ) : ℝ := 1 / (2+β)

def leftEdge (β : ℝ) : ℝ := (4+β) / (4+2*β)

structure WindowRate (β : ℝ) : Prop where
  pos : 0 < β
  le : β ≤ 1

namespace WindowRate

variable {β : ℝ} (r : WindowRate β)
include r

lemma edge : leftEdge β = 1/2 + splitAt β := by
  have := r.pos
  unfold leftEdge splitAt
  field_simp
  ring

lemma eq : 2*leftEdge β + splitAt β*β = 2 := by
  have := r.pos
  rw [r.edge]
  unfold splitAt
  field_simp
  ring

lemma split_lo : 1/3 ≤ splitAt β := by
  have := r.pos
  unfold splitAt
  rw [le_div_iff₀ (by positivity)]
  linarith [r.le]

lemma split_hi : splitAt β < 1/2 := by
  have := r.pos
  unfold splitAt
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma edge_lo : 5/6 ≤ leftEdge β := by linarith [r.edge,r.split_lo]

lemma edge_hi : leftEdge β < 1 := by linarith [r.edge,r.split_hi]

lemma cost : splitAt β*β ≤ 1/3 := by linarith [r.eq,r.edge_lo]

lemma length {k H : ℕ} (hH : dy k (splitAt β*β) ≤ 4*H) :
    dy k (splitAt β*β) ≤ 4*((min H (2^(k/3)):ℕ):ℝ) := by
  rw [Nat.cast_min,Nat.cast_pow,Nat.cast_ofNat]
  rcases le_total (H:ℝ) (2^(k/3)) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  exact (dy_mono k r.cost).trans (by linarith [(dy_third k).2,dy_pos k (1/3)])

lemma cost_square {k J : ℕ} (hj : dy k (splitAt β*β) ≤ 4*J) :
    (4*dy k 1)^2/J ≤ 64*(dy k (leftEdge β))^2 := by
  have ht := dy_pos k (splitAt β*β)
  have hl : (0:ℝ) < J := by linarith
  rw [div_le_iff₀ hl,mul_pow,dy_pow,dy_pow]
  have he := mul_le_mul_of_nonneg_left hj (dy_pos k (leftEdge β * ↑(2:ℕ))).le
  rw [dy_mul] at he
  push_cast at he ⊢
  rw [show leftEdge β*2 + splitAt β*β = 1*2 by linarith [r.eq]] at he
  linarith

end WindowRate

end Degree
