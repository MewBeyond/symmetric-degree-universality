import Degree.Completion

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
variable {E : Curve} {F : Completion} {d : ℕ}

/-- Linear local cost even at wild places. -/
theorem level_linear (hr : Ramification E F) :
    ∃ C > (0:ℝ), ∀ d : ℕ, 0 < d → |F.logLevel d| ≤ C * dim d := by
  obtain ⟨m,w,r,hw,hc,he⟩ := hr
  let T := ∑ p ∈ E.conductor.primeFactors, log p * ∑ i ∈ range (m p), w p i
  have hn : 0 ≤ T := sum_nonneg fun p _ =>
    mul_nonneg (log_natCast_nonneg _) (sum_nonneg fun i _ => hw p i)
  refine ⟨T+1,by linarith,fun d hd => ?_⟩
  have hp := dim_pos d
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show T ≤ T+1 by linarith) hp.le)
  rw [he d hd,abs_of_nonneg (sum_nonneg fun p _ => mul_nonneg (log_natCast_nonneg _)
    (sum_nonneg fun i _ => mul_nonneg (hw p i) (Nat.cast_nonneg _)))]
  unfold T
  rw [sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [mul_assoc,sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hw p i)) (log_natCast_nonneg _)
  unfold dim
  exact_mod_cast hc p i d

def height (d : ℕ) := 1 + log ((d:ℝ)+1)

lemma height_ge (d : ℕ) : 1 ≤ height d := by
  have he : (1:ℝ) ≤ (d:ℝ)+1 := by simp
  exact le_add_of_nonneg_right (log_nonneg he)

lemma height_pos (d : ℕ) : 0 < height d := lt_of_lt_of_le one_pos (height_ge d)

lemma gamma_scale {i : ℕ} (hi : i ∈ range (2*d+1)) (z : ℂ) :
    log (3+‖z + shift d i‖) ≤ 4 * height d * (1+‖z‖) := by
  have hu : shift d i ≤ d+1 := by
    rw [mem_range] at hi
    unfold shift
    split_ifs <;> omega
  have ha : (shift d i : ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast hu
  have hv := norm_add_le z (shift d i:ℂ)
  rw [Complex.norm_natCast] at hv
  have hz := norm_nonneg z
  calc
    _ ≤ log (((d:ℝ)+1)*(4+‖z‖)) :=
      log_le_log (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) d])
    _ ≤ _ := by
      rw [log_mul (by positivity) (by positivity)]
      have hk := log_le_sub_one_of_pos (show 0<4+‖z‖ by positivity)
      unfold height
      nlinarith [log_nonneg (show (1:ℝ)≤(d:ℝ)+1 by simp)]

theorem arch_bound (h : ClassicalData E F) :
    ∃ C > (0:ℝ), ∀ d : ℕ, 0 < d → ∀ z : ℂ, 1/2 ≤ z.re →
      ‖F.arch d z‖ ≤ C * dim d * height d * (1+‖z‖) := by
  obtain ⟨B,hb,hB⟩ := level_linear h.ramification
  obtain ⟨G,hg,hG⟩ := h.digamma
  refine ⟨B+4*G,by positivity,fun d hd z hz => ?_⟩
  have ht := height_ge d
  have hm := dim_pos d
  have ha := norm_nonneg z
  unfold Completion.arch
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sum_le _ _) _).trans ?_)
  rw [norm_div,Complex.norm_real, Real.norm_eq_abs,Complex.norm_ofNat]
  have hu : |F.logLevel d|/2 ≤ B*dim d*height d*(1+‖z‖) := by
    have hv : |F.logLevel d|/2 ≤ B*dim d := by linarith [hB d hd,abs_nonneg (F.logLevel d)]
    exact hv.trans ((le_mul_of_one_le_right (by positivity) ht).trans
      (le_mul_of_one_le_right (by have := height_pos d; positivity) (by linarith)))
  have hs (i) (hi : i ∈ range (2*d+1)) :
      ‖F.gammaD (z + shift d i)‖ ≤ G*(4*height d*(1+‖z‖)) := by
    refine (hG _ ?_).trans (mul_le_mul_of_nonneg_left (gamma_scale hi z) hg.le)
    rw [Complex.add_re,Complex.natCast_re]
    exact hz.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine (add_le_add hu (sum_le_sum hs)).trans (le_of_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_range]
  unfold dim
  push_cast
  ring

end Degree
