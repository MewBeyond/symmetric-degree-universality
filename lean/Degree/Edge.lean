import Degree.Block
import Degree.Thin
import Degree.Cover

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

namespace CM

variable {k p : ℕ} {E : Curve}

def nearEdge (E : Curve) (k p : ℕ) : Prop :=
  4*(2:ℝ)^(k/3)*|sin (E.θ p)| < 1

lemma near_small (hp : p ∈ ordBlock E k) (he : nearEdge E k p) :
    (E.disc p:ℝ) ≤ 4*dy k (1/3) := by
  obtain ⟨hb,ho⟩ := mem_filter.mp hp
  have ht := (block_le hb).2
  rw [ho.1.disc_re]
  unfold nearEdge at he
  have hj : 2*dy k (1/3)*|sin (E.θ p)| ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right (dy_third k).2 (abs_nonneg (sin (E.θ p)))]
  have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (dy_pos k _).le)
    (abs_nonneg _)) hj 2
  rw [mul_pow,sq_abs,mul_pow,one_pow] at hsq
  calc
    _ ≤ 4*(4*dy k 1)*sin (E.θ p)^2 := by gcongr
    _ = (4*(dy k (1/3))^2 * sin (E.θ p)^2)*(4*dy k (1/3)) := by
        have hu : dy k 1 = (dy k (1/3))^3 := by rw [dy_pow]; norm_num
        rw [hu]; ring
    _ ≤ _ := mul_le_of_le_one_left (by have := dy_pos k (1/3); positivity) (by linarith)

lemma log_pay (hp : p ∈ ordBlock E k) :
    1+log (2*(4*dy k (1/3))) ≤ 16*log p := by
  obtain ⟨hb,ho⟩ := mem_filter.mp hp
  have ht := (block_log hb).1
  have hl : log 2 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast ho.1.1.two_le)
  rw [← mul_assoc,log_mul (by norm_num) (dy_ne _ _),dy_log,
    show (2:ℝ)*4 = 2^3 by norm_num, log_pow]
  push_cast
  have hw := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at hw
  linarith

lemma pay (hp : p ∈ ordBlock E k) :
    (1+log (2*(4*dy k (1/3))))*|sin (E.θ p)|⁻¹ ≤
      64*dy k (1/2)*(log p / √(E.disc p)) := by
  obtain ⟨hb,ho⟩ := mem_filter.mp hp
  have hl : √p ≤ 2*dy k (1/2) := by
    rw [← dy_sqrt, sqrt_le_iff]
    exact ⟨by positivity,by rw [mul_pow,sq_sqrt (dy_pos k _).le]; linarith [(block_le hb).2]⟩
  rw [CurveCharge ho.1]
  refine le_trans (mul_le_mul_of_nonneg_right (log_pay hp) (by positivity)) ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)) (sqrt_nonneg _))
      (mul_nonneg (by norm_num) (log_natCast_nonneg p))).trans (le_of_eq ?_)
  ring

theorem Points.close (C : Points E) (k : ℕ) :
    (∑ p ∈ ordBlock E k with nearEdge E k p, |sin (E.θ p)|⁻¹) ≤
      24576 * C.cost * dy k (5/6) := by
  let Y := 4*dy k (1/3)
  have hy : 1 ≤ Y := by unfold Y; linarith [dy_ge k (show (0:ℝ)≤1/3 by norm_num)]
  have hm : 0 < 1+log (2*Y) :=
    add_pos_of_pos_of_nonneg one_pos (log_nonneg (by linarith))
  let s := (ordBlock E k).filter (nearEdge E k)
  have hs (p : ℕ) (hp : p ∈ s) : E.Ord p ∧ (E.disc p:ℝ) ≤ Y :=
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2, near_small (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩
  apply le_of_mul_le_mul_left _ hm
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hp => pay (mem_filter.mp hp).1) ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (C.real_cost hy hs).2
    (by have := dy_pos k (1/2); positivity)).trans (le_of_eq ?_)
  have he : dy k (5/6) = dy k (1/2)*dy k (1/3) := by rw [dy_mul];norm_num
  unfold Y
  rw [he]
  ring

end CM

end Degree
