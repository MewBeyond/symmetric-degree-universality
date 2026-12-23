import Degree.Interval

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E : Curve} {β : ℝ}

def scaleBound (β σ : ℝ) (k : ℕ) := logCost k ^ 3 * dy k (leftEdge β-σ)

lemma scale_pos (β σ : ℝ) (k : ℕ) : 0 < scaleBound β σ k :=
  mul_pos (pow_pos (lc_pos k) _) (dy_pos k _)

lemma scale_sum {σ : ℝ} (hs : leftEdge β < σ) : Summable (scaleBound β σ) :=
  dy_summable (sub_neg.mpr hs) _

lemma scale_compare {a b σ : ℝ} {s : ℂ} (hab : a ≤ b) (hs : σ ≤ s.re) (k : ℕ) :
    logCost k^2*dy k (a-s.re) ≤ logCost k^3*dy k (b-σ) :=
  mul_le_mul (pow_le_pow_right₀ (lc_ge _) (by decide)) (dy_mono k (by linarith))
    (dy_pos _ _).le (pow_nonneg (lc_pos _).le _)

lemma SmoothPrime.low (h : SmoothPrime E) (r : WindowRate β) {R C : ℝ}
    (hr : 0 < R) (hc : 1 ≤ C) :
    ∃ B > (0:ℝ), ∀ k d : ℕ, 0 < d → (d:ℝ) ≤ C*dy k (splitAt β) →
      ∀ σ : ℝ, 0 ≤ σ → ∀ s : ℂ, ‖s‖ ≤ R → σ ≤ s.re →
        ‖ordinary E k d s‖ ≤ B*scaleBound β σ k := by
  obtain ⟨A,ha,hA⟩ := h.capped hr hc
  obtain ⟨B,hb,hB⟩ := h.spike
  refine ⟨A+B,by positivity,fun k d hd hn σ hp s hs he => ?_⟩
  have ht := hA _ (by linarith [r.split_lo] : 0 ≤ splitAt β) (by linarith [r.split_hi])
    k d hd hn s hs
  rw [← sub_eq_of_eq_add (first_split E k d s),add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (ht.trans ?_) ?_)
  · rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_left (scale_compare r.edge.ge he k) ha.le
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine (spike_bound hp he _ _).trans
    ((mul_le_mul_of_nonneg_right (hB k) (dy_pos _ _).le).trans ?_)
  rw [mul_assoc, dy_mul,← sub_eq_add_neg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (scale_compare (by linarith [r.edge_lo] : 3/4 ≤ leftEdge β)
    (show σ ≤ (σ:ℂ).re from le_rfl) k) hb.le

/-- Uniform in the initial index and length. -/
def BlockRMS (E : Curve) (β : ℝ) (a : ℕ) : Prop :=
  ∀ R C : ℝ, 0 < R → 1 ≤ C → ∃ B > (0:ℝ), ∀ k d H N : ℕ,
    0 < H → 0 < d → (∀ i < H, ((d+2*a*i:ℕ):ℝ) ≤ C*N) →
    (N:ℝ)^β ≤ 4*H → ∀ σ : ℝ, 0 ≤ σ → ∀ s : ℂ, ‖s‖ ≤ R → σ ≤ s.re →
      (∑ i ∈ range H, ‖ordinary E k (d+2*a*i) s‖^2) ≤
        H * (B * scaleBound β σ k ^ 2)

theorem block_rms (h : SmoothPrime E) (C : CM.Points E) (r : WindowRate β)
    {a : ℕ} (ha : 0 < a) : BlockRMS E β a := by
  intro R D hr hd
  obtain ⟨B,hb,hB⟩ := trace_interval h C ha
  obtain ⟨A,ht,hA⟩ := h.low r hr hd
  refine ⟨A^2+5*B,by positivity,fun k d H N hH hu hc hv σ hp s hs he => ?_⟩
  have hn : (0:ℝ)<H := by exact_mod_cast hH
  rcases le_total (N:ℝ) (dy k (splitAt β)) with hlo|hhi
  · have hm := hA k
    have hi (i : ℕ) (hi : i ∈ range H) :=
      pow_le_pow_left₀ (norm_nonneg _) (hm (d+2*a*i) (by omega)
        ((hc i (mem_range.mp hi)).trans (mul_le_mul_of_nonneg_left hlo (by linarith))) σ hp s hs he) 2
    refine (sum_le_sum hi).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_pow]
    gcongr
    linarith
  have ho : dy k (splitAt β*β) ≤ 4*H := by
    have hw := Real.rpow_le_rpow (dy_pos _ _).le hhi r.pos.le
    rw [dy, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at hw
    unfold dy
    rw [mul_right_comm]
    exact hw.trans hv
  refine (hB k d H hH σ hp s he).trans (mul_le_mul_of_nonneg_left ?_ hn.le)
  refine (mul_le_mul_of_nonneg_left (errors_scaled r ho σ) hb.le).trans ?_
  unfold scaleBound
  nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (logCost k^3*dy k (leftEdge β-σ)))]

end Degree
