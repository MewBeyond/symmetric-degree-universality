import Degree.Domination

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

lemma first_tiny {E : Curve} (h : SmoothPrime E) {σ R ε : ℝ}
    (hs : 1/2 < σ) (hr : 0 < R) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ s : ℂ, σ ≤ s.re → ‖s‖ ≤ R →
      ‖primary E d s / dim d‖ < ε := by
  obtain ⟨C,hc,hb⟩ := h _ hr
  let a (k : ℕ) := 16 * dy k (1/2-σ) * dy k 1
  let b (k : ℕ) := (3*C+16)*(logCost k ^ 2 * dy k (1/2-σ))
  have ha (k : ℕ) : 0 ≤ a k := by
    unfold a
    have := dy_pos k (1/2-σ)
    have := dy_pos k 1
    positivity
  have hbb (k : ℕ) : 0 ≤ b k := by
    unfold b
    have := dy_pos k (1/2-σ)
    positivity
  have ht : Summable b := (dy_summable (by linarith : 1/2-σ < 0) 2).mul_left _
  filter_upwards [tannery ha hbb ht he,eventually_gt_atTop 0] with d hd hd'
  intro s hσ hR
  rw [primary,← tsum_div_const]
  apply hd
  · intro k
    rw [norm_over]
    exact div_le_div_of_nonneg_right (first_crude _ _ _ (by linarith) hσ) (dim_pos _).le
  intro k
  rw [norm_over, div_le_iff₀ (dim_pos d)]
  have hc' := lc_pos k
  have hx := dy_pos k (1/2-σ)
  have hy := dim_pos d
  by_cases hsmall : (d:ℝ) ≤ dy k 1
  · have hht : height d ≤ 3*logCost k := by
      simpa only [show (1:ℝ)+2=3 by norm_num] using height_bound (C:=1) le_rfl (by simpa using hsmall : (d:ℝ) ≤ 1*dy k 1)
    refine (hb _ hd' k s hR).trans ?_
    calc
      _ ≤ C * dim d * (3*logCost k) * logCost k * dy k (1/2-σ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hht (by positivity)) hc'.le)
          (dy_mono _ (by linarith)) (dy_pos _ _).le (by positivity)
      _ = 3*C*(logCost k^2 * dy k (1/2-σ))*dim d := by ring
      _ ≤ _ := by
        unfold b
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (by positivity)) hy.le
  · refine (first_crude E k d (by linarith) hσ).trans ?_
    have hpd : dy k 1 ≤ dim d := by unfold dim; linarith [Nat.cast_nonneg (α:=ℝ) d]
    have hc1 : 1 ≤ logCost k ^ 2 := one_le_pow₀ (lc_ge _)
    unfold b
    exact mul_le_mul (mul_le_mul (by linarith) (le_mul_of_one_le_left hx.le hc1) hx.le
      (by positivity)) hpd (dy_pos _ _).le (hbb k)

end Degree
