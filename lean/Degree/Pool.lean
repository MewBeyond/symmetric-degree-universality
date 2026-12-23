import Degree.Budget

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

variable {V : Type} [NormedAddCommGroup V] {ι : Type}
  {s : Finset ι} {t : Finset ℕ} {w : ℕ → ℝ}

lemma weighted_sum_sq (hw : ∀ k, 0 < w k) (v : ℕ → V) :
    ‖∑ k ∈ t, v k‖^2 ≤ (∑ k ∈ t, w k) * ∑ k ∈ t, ‖v k‖^2 / w k := by
  have h := sum_mul_sq_le_sq_mul_sq t (fun k => √(w k)) (fun k => ‖v k‖/√(w k))
  simp_rw [div_pow, sq_sqrt (hw _).le, mul_div_cancel₀ _ (sqrt_pos.mpr (hw _)).ne'] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h

lemma pool (hw : ∀ k, 0 < w k) {v : ℕ → ι → V} {D : ℝ}
    (hb : ∀ k, ∑ i ∈ s, ‖v k i‖^2 ≤ D * w k ^ 2) :
    (∑ i ∈ s, ‖∑ k ∈ t, v k i‖^2) ≤ D * (∑ k ∈ t, w k)^2 := by
  refine (sum_le_sum (fun i _ => weighted_sum_sq (t:=t) hw (fun k => v k i))).trans ?_
  rw [← mul_sum,sum_comm (s:=s),sq,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg (fun k _ => (hw k).le))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_div, div_le_iff₀ (hw k),mul_assoc,← sq]
  exact hb k

/-- Finite dual Cauchy estimates pass to a tail of the prescribed series.
No interchange of a growing degree limit with a Dirichlet series is needed. -/
theorem pool_tail (hw : ∀ k, 0 < w k) {v : ℕ → ι → V} {D : ℝ}
    (hn : 0 ≤ D) (hb : ∀ k, ∑ i ∈ s, ‖v k i‖^2 ≤ D * w k ^ 2)
    {f : ι → V} (hf : ∀ i ∈ s, HasSum (fun k => v k i) (f i))
    {a : ℕ} {δ : ℝ} (ht : ∀ t : Finset ℕ, (∀ k ∈ t, a ≤ k) → ∑ k ∈ t, w k < δ) :
    (∑ i ∈ s, ‖f i - ∑ k ∈ range a, v k i‖^2) ≤ D * δ^2 := by
  have h := tendsto_finset_sum s (fun i hi =>
    (((hf i hi).tendsto_sum_nat.sub
      (tendsto_const_nhds (x:=∑ k ∈ range a, v k i))).norm.pow 2))
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop a] with b ha
  simp_rw [← sum_sdiff (range_subset_range.mpr ha),add_sub_cancel_right]
  refine (pool hw hb).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun k _ => (hw k).le)) (ht _ ?_).le 2) hn)
  intro k hk
  exact le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hk).2)

end Degree
