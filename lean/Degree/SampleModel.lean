import Degree.Decomposition
import Degree.DialModel

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {A : Arena} {E : Curve} {J : Finset Line}
  {β δ : ℝ} {e l k N H : ℕ}

lemma high_uniform (Γ : A.Rims (leftEdge β)) (r : WindowRate β)
    (ha : leftEdge β < A.K.lo) (hd : 0 < δ) (E : Curve) (J : Finset Line) :
    ∀ᶠ k : ℕ in atTop, ∀ n, ‖A.remainder E J (tiles k) n‖ ≤ δ := by
  have hs := r.edge_lo.trans_lt Γ.margin
  have h := (strong_sum hs).mul_left (Real.sqrt Γ.cost)
  obtain ⟨U,hu⟩ := summable_iff_vanishing.mp h _ (gt_mem_nhds hd)
  filter_upwards [tiles_tend.eventually (eventually_ge_atTop U)] with k hk
  intro n
  refine (pi_norm_le_iff_of_nonneg hd.le).mpr fun j => ?_
  let d := j.val.index n
  have ht : Tendsto (fun t : Finset Pair => ∑ u ∈ t, A.read (ordCell E d u))
      atTop (𝓝 (A.high E d)) := high_sum (r.edge_lo.trans_lt ha) E d
  apply le_of_tendsto (ht.sub (tendsto_const_nhds
    (x:=∑ u ∈ tiles k, A.read (ordCell E d u)))).norm
  filter_upwards [eventually_ge_atTop (tiles k)] with t hU
  rw [← sum_sdiff_eq_sub hU]
  have hh : ∑ u ∈ t \ tiles k, Real.sqrt Γ.cost * strongCost Γ.σ u < δ :=
    hu _ (Disjoint.mono_right hk sdiff_disjoint)
  exact (norm_sum_le _ _).trans ((sum_le_sum fun u _ => Γ.single (strong_nn Γ.σ u)
    (cell_diff E d u).differentiableOn (fun _ hz _ => ord_cost E d hs hz u)).trans hh.le)

lemma preview_hit (h : SmoothPrime E) (ha : 5/6 < A.K.lo) (R : Run J β N H l e) (i : ℕ) :
    A.centered E J (step e l i) - A.preview E J e k (spin E ^ i * spin E ^ l) =
    A.farPart E J k (step e l i) + A.remainder E J (tiles k) (step e l i) := by
  rw [preview,mul_comm,← pow_add,step,decompose h ha
    (fun j => Line.step_pos (R.start j) i) Nat.lt_two_pow_self.le (tiles k)]
  abel

theorem empirical_energy (Γ : A.Rims (leftEdge β)) (s : SmoothPrime E)
    (C : CM.Points E) (r : WindowRate β) (ha : leftEdge β < A.K.lo)
    (J : Finset Line) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ {N H l e}, Run J β N H l e →
      (∑ i ∈ range H, ‖A.centered E J (step e l i) -
        A.preview E J e k (spin E ^ i * spin E ^ l)‖^2) ≤ H * δ^2 := by
  filter_upwards [high_uniform Γ r ha (half_pos hd) E J,
    far_energy Γ s C r ha J (sq_pos_of_pos (half_pos hd))] with k hh hf
  intro N H l e R
  simp_rw [preview_hit s (r.edge_lo.trans_lt ha) R]
  have he (i : ℕ) (_hi : i ∈ range H) :
      ‖A.farPart E J k (step e l i) + A.remainder E J (tiles k) (step e l i)‖^2 ≤
      2*‖A.farPart E J k (step e l i)‖^2 + 2*(δ/2)^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add le_rfl (hh _))) 2).trans ?_
    nlinarith [sq_nonneg (‖A.farPart E J k (step e l i)‖-δ/2)]
  apply le_trans (sum_le_sum he)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  linarith [hf R]

end Arena

end Degree
