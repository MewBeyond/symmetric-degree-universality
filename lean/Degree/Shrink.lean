import Degree.CircleEnergy
import Degree.Arena

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real Metric

lemma shrink_step {g : ℂ → ℂ} {K B : Set ℂ} {C d : ℝ} {z : ℂ} (hd : 0 < d)
    (h : AnalyticOnNhd ℂ g K) (hn : 0 ≤ C)
    (hs : closedBall z d ⊆ B) (hk : B ⊆ K)
    (hb : ∀ w ∈ B, ‖g w‖^2 ≤ C) : ‖deriv g z‖^2 ≤ C/d^2 := by
  have ha : DifferentiableOn ℂ g (closure (ball z d)) :=
    h.differentiableOn.mono ((closure_minimal ball_subset_closedBall
      isClosed_closedBall).trans (hs.trans hk))
  have ht := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C:=√C) hd ha.diffContOnCl
    (fun w hw => le_sqrt_of_sq_le (hb w (hs (sphere_subset_closedBall hw))))
  simpa only [div_pow,sq_sqrt hn] using pow_le_pow_left₀ (norm_nonneg _) ht 2

/-- A common radius and constant for every requested derivative. -/
lemma shrink_all {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ d C : ℝ, 0 < d ∧ d ≤ r ∧ 0 < C ∧ ∀ (g : ℂ → ℂ) (c : ℂ),
      AnalyticOnNhd ℂ g (closedBall c r) → ∀ z ∈ closedBall c d,
      ∀ k ≤ n, ‖iteratedDeriv k g z‖ ^ 2 ≤ C * rim c r g := by
  induction n with
  | zero =>
    refine ⟨r/2,(2*π)⁻¹*2,by positivity,by linarith,by positivity,?_⟩
    intro g c hg z hz k hk
    have hk' : k = 0 := by omega
    rw [hk',iteratedDeriv_zero,mul_assoc]
    exact inner_bound hr hg hz
  | succ n ih =>
    obtain ⟨d,C,hd,hd',hc,hh⟩ := ih
    refine ⟨d/2,C+C/(d/2)^2,by positivity,by linarith,by positivity,?_⟩
    intro g c hg z hz k hk
    have hn := rim_nn c r g
    rw [add_mul]
    rcases k with _|j
    · exact (hh _ _ hg z (closedBall_subset_closedBall (by linarith) hz) 0
        (Nat.zero_le _)).trans (le_add_of_nonneg_right (by positivity))
    · rw [iteratedDeriv_succ]
      have hj : AnalyticOnNhd ℂ (iteratedDeriv j g) (closedBall c r) :=
        fun w hw => iter_analytic (hg w hw) j
      have he : closedBall z (d/2) ⊆ closedBall c d :=
        closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hz])
      have hn' := shrink_step (half_pos hd) hj (mul_nonneg hc.le hn)
        he (closedBall_subset_closedBall hd') (fun w hw => hh _ _ hg w hw j (by omega))
      refine hn'.trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact le_of_eq (by ring)

end Degree
