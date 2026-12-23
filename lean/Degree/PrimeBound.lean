import Degree.EulerCut

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Derived uniform smooth prime estimate. -/
def SmoothPrime (E : Curve) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C > (0:ℝ), ∀ d : ℕ, 0 < d → ∀ k : ℕ, ∀ s : ℂ, ‖s‖ ≤ R →
    ‖first E k d s‖ ≤ C * dim d * height d * logCost k * dy k (1/2-s.re)

open Real

theorem smooth_prime {E : Curve} {F : Completion} (g : ClassicalData E F)
    (h : P3 F) (m : MellinInput) : SmoothPrime E := by
  intro R hR
  obtain ⟨A,ha,hA⟩ := smooth_all g h m hR
  refine ⟨A+(6+(6*E.conductor).primeFactors.card)*exp (R*log 4),by positivity,fun d hd k s hs => ?_⟩
  have he := remove_pp g hd k s
  have h0 := sub_eq_of_eq_add he
  rw [← h0]
  refine (norm_sub_le _ _).trans ((add_le_add (hA d hd k s hs) (remove_cost g hd hs k)).trans
    (le_of_eq (by ring)))

lemma height_bound {C : ℝ} {k d : ℕ} (hc : 1 ≤ C) (hd : (d:ℝ) ≤ C*dy k 1) :
    height d ≤ (C+2)*logCost k := by
  have ht : (d:ℝ)+1 ≤ (C+1)*dy k 1 := by linarith [dy_ge k zero_le_one]
  have hlog := log_le_log (by positivity) ht
  rw [log_mul (by linarith) (dy_ne k 1), dy_log] at hlog
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold height logCost
  nlinarith [log_le_sub_one_of_pos (by linarith : 0<C+1),Nat.cast_nonneg (α:=ℝ) k]

lemma dim_bound {C a : ℝ} {k d : ℕ} (ha : 0 ≤ a) (hd : (d:ℝ) ≤ C*dy k a) :
    dim d ≤ (2*C+1)*dy k a := by
  unfold dim
  linarith [dy_ge k ha]

/-- The exponents 1/2 and a are kept separate until the dyadic comparison. -/
lemma SmoothPrime.capped {E : Curve} (h : SmoothPrime E) {R C : ℝ} (hr : 0 < R) (hc : 1 ≤ C) :
    ∃ A > (0:ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∀ k d : ℕ, 0 < d → (d:ℝ) ≤ C*dy k a →
      ∀ s : ℂ, ‖s‖ ≤ R → ‖first E k d s‖ ≤
      A * logCost k^2 * dy k (1/2+a-s.re) := by
  obtain ⟨B,hb,hB⟩ := h _ hr
  have hp : 0 < C := by linarith
  refine ⟨B*(2*C+1)*(C+2),by positivity,fun a ha ha' k d hd hd' s hs => ?_⟩
  have hu := dy_pos k (1/2-s.re)
  have hm := dim_pos d
  have ht := height_pos d
  have hj := lc_pos k
  have hf := height_bound hc (hd'.trans (mul_le_mul_of_nonneg_left (dy_mono k ha') hp.le))
  refine (hB d hd k s hs).trans (le_trans
    (b:= B*((2*C+1)*dy k a)*((C+2)*logCost k)*logCost k*dy k (1/2-s.re)) ?_ ?_)
  · have hw := dy_pos k a
    gcongr
    exact dim_bound ha hd'
  · rw [show 1/2+a-s.re = a+(1/2-s.re) by ring,← dy_mul]
    exact le_of_eq (by ring)

end Degree
