import Degree.PrimeBound
import Degree.Spike

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def massSS (E : Curve) (k : ℕ) := ∑ p ∈ goodBlock E k with E.SS p, weight k p

lemma good_mass (E : Curve) (k : ℕ) : (∑ p ∈ goodBlock E k, weight k p) ≤ 4*dy k 1 := by
  refine (sum_le_sum (s:=goodBlock E k) fun p _ => weight_le k p).trans ?_
  simp
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset E.Good (block k))))
    (block_size k)

lemma first_zero (E : Curve) (k d : ℕ) :
    ‖first E k d 0‖ = |∑ p ∈ goodBlock E k, weight k p * charE d (E.θ p)| := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simp only [first,atom,mul_zero,Complex.exp_zero,mul_one,Complex.ofReal_sum,
    Complex.ofReal_mul]

theorem SmoothPrime.tests {E : Curve} (h : SmoothPrime E) {C : ℝ} (hc : 1 ≤ C) :
    ∃ A > (0:ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∀ k D : ℕ, (D:ℝ) ≤ C*dy k a →
        Angles.Tests (goodBlock E k) E.θ (weight k) D (4*dy k 1)
          (A*logCost k^2*dy k (1/2+a)) := by
  obtain ⟨A,hA,hb⟩ := h.capped one_pos hc
  refine ⟨A,hA,fun a ha ht k D hd => ?_⟩
  have hp := dy_pos k 1
  have hv : 0 ≤ A*logCost k^2*dy k (1/2+a) :=
    mul_nonneg (by positivity) (dy_pos _ _).le
  refine ⟨fun _ hx => (mem_filter.mp hx).2.sine.ne',by positivity,hv,fun j hj => ?_⟩
  by_cases hz : j=0
  · subst j
    simp only [charE_zero,mul_one,if_true]
    rw [abs_of_nonneg (sum_nonneg fun _ _ => weight_nonneg _ _)]
    exact (good_mass _ _).trans (le_add_of_nonneg_left hv)
  rw [if_neg hz,add_zero,← first_zero]
  simpa using hb a ha ht k j (Nat.pos_of_ne_zero hz) ((Nat.cast_le.mpr hj).trans hd)
    0 (by norm_num)

/-- Dyadic trace-zero count with the smooth weight. -/
def ThinSS (E : Curve) : Prop :=
  ∃ B > (0:ℝ), ∀ k : ℕ, massSS E k ≤ B*logCost k^2*dy k (3/4)

theorem SmoothPrime.spike {E : Curve} (h : SmoothPrime E) : ThinSS E := by
  obtain ⟨A,ha,ht⟩ := h.tests (show (1:ℝ)≤2 by norm_num)
  refine ⟨A+8, by positivity, fun k => ?_⟩
  have hd : ((2*2^(k/4):ℕ):ℝ) ≤ 2*dy k (1/4) := by
    push_cast; exact mul_le_mul_of_nonneg_left (dy_fourth _).1 (by norm_num)
  have hv := (ht (1/4) (by norm_num) (by norm_num) k _ hd).supersingular
    (M:=2^(k/4)) le_rfl (fun _ _ => weight_nonneg _ _) (by positivity)
  norm_num at hv
  have hb : 4 * dy k 1 / 2^(k/4) ≤ 8 * dy k (3/4) := by
    rw [div_le_iff₀ (by positivity)]
    have hp := mul_le_mul_of_nonneg_left (dy_fourth k).2 (dy_pos k (3/4)).le
    rw [dy_mul,show (3:ℝ)/4+1/4=1 by norm_num] at hp
    linarith
  have hc := mul_le_mul_of_nonneg_right (one_le_pow₀ (lc_ge k) (n:=2)) (dy_pos k (3/4)).le
  unfold massSS
  linarith

end Degree
