import Degree.Second

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Angles

def TraceInterval (E : Curve) (a : ℕ) : Prop :=
  ∃ B > (0:ℝ), ∀ (k d H : ℕ), 0 < H → ∀ σ : ℝ, 0 ≤ σ → ∀ s : ℂ, σ ≤ s.re →
    (∑ i ∈ range H, ‖ordinary E k (d+2*a*i) s‖^2) ≤ H * (B * errors k H σ)

/-- A translated second moment for each ordinary prime scale. The starting
degree is arbitrary and no spacing between distinct prime angles is needed. -/
theorem trace_interval {E : Curve} (h : SmoothPrime E) (C : CM.Points E)
    {a : ℕ} (ha : 0 < a) : TraceInterval E a := by
  obtain ⟨A,hA,ht⟩ := h.angular a
  let U := (2:ℝ)^16*(4*A^2+768)
  let V := 24576*C.cost
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := mul_pos (by norm_num) C.positive
  refine ⟨2*V^2+2*U,by positivity,fun k d H hH σ hσ s hs => ?_⟩
  let J := min H (2^(k/3))
  have hj : 0 < J := lt_min hH (by positivity)
  have hd : 4*a*J+2*2^(k/3) ≤ 4*a*2^(k/3)+2*2^(k/3) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _
  let F := fun i => sample (goodBlock E k) E.θ (farCoeff E k s) (d+2*a*i)
  have hf : (∑ i ∈ range H, ‖F i‖^2) ≤ H * (U * errors k H σ) :=
    ((ht k).translated a d ha hj (min_le_left _ _) hd (fun _ hp => far_major E k hσ hs hp)).trans
      (mul_le_mul_of_nonneg_left (far_cost hH) (Nat.cast_nonneg _))
  have hm (i : ℕ) : ‖ordinary E k (d+2*a*i) s‖^2 ≤ 2*(V^2 * errors k H σ) + 2*‖F i‖^2 := by
    let e := ordinary E k (d+2*a*i) s - F i
    have he : ‖e‖ ≤ V*budget k σ := by
      refine (near_bound C k _ hσ hs).trans (mul_le_mul_of_nonneg_left ?_ hV.le)
      exact le_mul_of_one_le_left (dy_pos _ _).le (one_le_pow₀ (lc_ge k))
    have hu := norm_add_sq e (F i)
    rw [show e+F i = ordinary E k (d+2*a*i) s from sub_add_cancel _ _] at hu
    refine hu.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
    refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  refine (sum_le_sum fun i _ => hm i).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,← mul_sum]
  linarith

lemma errors_scaled {β : ℝ} (r : WindowRate β) {H k : ℕ}
    (hh : dy k (splitAt β * β) ≤ 4 * H) (σ : ℝ) :
    errors k H σ ≤ 5 * (logCost k^3 * dy k (leftEdge β - σ))^2 := by
  have ht := dy_pos k (splitAt β*β)
  have hp : (0:ℝ) < H := by linarith
  unfold errors budget
  let b := logCost k ^ 3 * dy k (leftEdge β - σ)
  have hv : logCost k^3*dy k (5/6-σ) ≤ b :=
    mul_le_mul_of_nonneg_left (dy_mono _ (by linarith [r.edge_lo]))
      (pow_nonneg (lc_pos _).le _)
  have hw := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (lc_pos _).le _) (dy_pos _ _).le) hv 2
  have hu : (logCost k ^ 3 * dy k (1-σ))^2 / H ≤ 4*b^2 := by
    rw [div_le_iff₀ hp]
    have hs := mul_le_mul_of_nonneg_left hh (sq_nonneg b)
    refine le_trans (b:=b^2*dy k (splitAt β*β)) ?_ (hs.trans (le_of_eq (by ring)))
    unfold b
    rw [mul_pow,mul_pow,dy_pow,dy_pow,mul_assoc,dy_mul]
    rw [show (leftEdge β-σ)*↑(2:ℕ) + splitAt β*β = (1-σ)*↑(2:ℕ) by
        push_cast; linarith [r.eq]]
  change _ ≤ 5 * b^2
  linarith

end Degree
