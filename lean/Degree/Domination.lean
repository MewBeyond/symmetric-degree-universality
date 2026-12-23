import Degree.Logarithm
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

theorem dim_top : Tendsto dim atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  intro d
  unfold dim
  change (d:ℝ) ≤ _
  linarith [Nat.cast_nonneg (α:=ℝ) d]

/-- A two-scale form of Tannery's argument. The first majorant need
not be summable. -/
lemma tannery {ι : Type} {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : Summable b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ f : ι → ℂ,
      (∀ i, ‖f i‖ ≤ a i / dim d) → (∀ i, ‖f i‖ ≤ b i) → ‖∑' i, f i‖ < ε := by
  let u (d : ℕ) (i : ι) := min (a i / dim d) (b i)
  have hn (d i) : 0 ≤ u d i := le_min (div_nonneg (ha _) (dim_pos _).le) (hb _)
  have ht : Tendsto (fun d => ∑' i, u d i) atTop (𝓝 (∑' _ : ι, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (g:=fun _ => (0:ℝ)) h (fun i => ?_)
      (Eventually.of_forall fun d i => ?_)
    · simpa only [min_eq_left (hb i)] using
        (dim_top.const_div_atTop (a i)).min (tendsto_const_nhds (x:=b i))
    · rw [norm_of_nonneg (hn d i)]
      exact min_le_right _ _
  rw [tsum_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with d hd
  intro f hfa hfb
  have hud : Summable (u d) :=
    Summable.of_nonneg_of_le (hn d) (fun _ => min_le_right _ _) h
  have hf : ∀ i, ‖f i‖ ≤ u d i := fun i => le_min (hfa i) (hfb i)
  have hf' : Summable (fun i => ‖f i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf hud
  exact lt_of_le_of_lt ((norm_tsum_le_tsum_norm hf').trans (hf'.tsum_le_tsum hf hud)) hd

lemma norm_over (z : ℂ) (d : ℕ) : ‖z / (dim d:ℂ)‖ = ‖z‖ / dim d := by
  rw [norm_div,Complex.norm_real,norm_of_nonneg (dim_pos d).le]

lemma first_crude (E : Curve) (k d : ℕ) {s : ℂ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hs : σ ≤ s.re) :
    ‖first E k d s‖ ≤ 16 * dy k (1/2-σ) * dy k 1 := by
  calc
    _ ≤ ∑ p ∈ goodBlock E k, weight k p * (4 * dy k (1/2-σ)) := by
      refine norm_sum_le_of_le _ fun p hp => ?_
      obtain ⟨ht,hg⟩ := mem_filter.mp hp
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        norm_of_nonneg (weight_nonneg _ _),norm_eq_abs,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
      have hi : |charE d (E.θ p)| ≤ 4*dy k (1/2) :=
        (charE_inv hg.sine.ne' d).trans (hg.inv_sin.trans (by linarith [block_sqrt ht]))
      refine (mul_le_mul (atom_dy ht hσ hs) hi (abs_nonneg _) (dy_pos _ _).le).trans ?_
      rw [sub_eq_add_neg,← dy_mul]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (good_mass E k)
        (mul_pos (by norm_num) (dy_pos _ _)).le).trans ?_
      exact le_of_eq (by ring)

end Degree
