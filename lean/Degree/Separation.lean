import Degree.Laws

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : ℕ → Fin D → V} {S : Set ℕ}

theorem separation (hd : 0 < D) (hz : ∀ p, ∑ i, X p i = 0)
    {v : V} (h : v ∉ closure (choices S X)) :
    ∃ (L : V →L[ℝ] ℝ) (u : ℕ → ℝ), 0 < L v ∧ Summable u ∧
      (∀ p, 0 ≤ u p) ∧ ∀ p ∈ S, ∀ k, L (X p k) ≤ u p := by
  obtain ⟨L,b,hb,hv⟩ := geometric_hahn_banach_closed_point
    (choices_convex hd hz).closure isClosed_closure h
  have h0 : (0:V) ∈ choices S X := ⟨∅,fun _ => Law.fair hd,by simp,by simp⟩
  have hb0 : 0 < b := by simpa using hb 0 (subset_closure h0)
  have hh (p : ℕ) : ∃ k, ∀ i, L (X p i) ≤ L (X p k) := by
    obtain ⟨k,_,hk⟩ := univ.exists_max_image (fun i => L (X p i))
      ⟨⟨0,hd⟩,mem_univ _⟩
    exact ⟨k,fun _ => hk _ (mem_univ _)⟩
  choose k hk using hh
  let u (p : ℕ) := if p ∈ S then L (X p (k p)) else 0
  have hu (p : ℕ) : 0 ≤ u p := by
    unfold u
    split
    · have ht : ∑ i, L (X p i) ≤ ∑ _ : Fin D, L (X p (k p)) :=
        sum_le_sum (fun i _ => hk p i)
      rw [← map_sum,hz,map_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
      exact nonneg_of_mul_nonneg_right ht (by positivity : (0:ℝ) < D)
    · exact le_rfl
  refine ⟨L,u,hb0.trans hv,summable_of_sum_le (c:=b) hu ?_,hu,
    fun p hp i => by simp only [u,if_pos hp];exact hk p i⟩
  intro P
  let Q := P.filter (fun p => p ∈ S)
  have ht : (∑ p ∈ Q, X p (k p)) ∈ choices S X :=
    ⟨Q,fun p => Law.sure (k p),fun p hp => (mem_filter.mp hp).2,by simp⟩
  have hv' := hb _ (subset_closure ht)
  rw [map_sum] at hv'
  unfold u
  rw [← sum_filter]
  exact hv'.le

end Degree
