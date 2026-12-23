import Degree.Score

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {V : Type} [NormedAddCommGroup V] {f : Dials → ℝ} {g : Dials → V}
  {δ η : ℝ} {E : Curve} {H : ℕ} {z : Dials}

lemma score_cap (hf : ∀ z, 0 ≤ f z) (hb : ∀ z, f z ≤ 1) (x : Dials) :
    score f g δ x ≤ δ^2 := by
  calc
    _ ≤ f x * δ^2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (hf x)
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (hb _)

lemma score_test (hδ : 0 < δ) (hf : ∀ z, 0 ≤ f z) (hb : ∀ z, f z ≤ 1)
    {x : Dials} {v : V} (h : ‖v‖^2 < score f g δ x) :
    0 < f x ∧ ‖g x‖ < δ ∧ ‖v‖ < δ := by
  have h1 := (sq_nonneg _).trans_lt h
  have hp := pos_of_mul_pos_right h1 (hf x)
  exact ⟨pos_of_mul_pos_left h1 hp.le, lt_of_pow_lt_pow_left₀ 2 hδ.le
    (sub_pos.mp hp),lt_of_pow_lt_pow_left₀ 2 hδ.le (h.trans_le (score_cap hf hb _))⟩

/-- Unconditional subtraction of the far part, after a positive lower
bound for the joint finite event has been obtained. -/
theorem count_score (hδ : 0 < δ) (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    {far : ℕ → V} {ok : ℕ → Prop} [DecidablePred ok]
    (hit : ∀ i < H, 0 < f (spin E ^ i * z) → ‖g (spin E ^ i * z)‖ < δ →
      ‖far i‖ < δ → ok i)
    (hs : H * (η * δ^2/4) ≤ visits E H z (score f g δ))
    (hr : ∑ i ∈ range H, ‖far i‖^2 ≤ H * (η * δ^2/8)) :
    H * (η / 8) ≤ ((range H).filter ok).card := by
  have he (i : ℕ) (hi : i ∈ range H) :
      score f g δ (spin E ^ i * z) - ‖far i‖^2 ≤ if ok i then δ^2 else 0 := by
    split
    · exact (sub_le_self _ (sq_nonneg _)).trans (score_cap hf hb _)
    · by_contra! hh
      obtain ⟨ha,hg,hv⟩ := score_test hδ hf hb (sub_pos.mp hh)
      exact ‹¬ ok i› (hit i (mem_range.mp hi) ha hg hv)
  have hl := sum_le_sum he
  rw [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hl
  unfold visits at hs
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hδ)
  linarith

end Degree
