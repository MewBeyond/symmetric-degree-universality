import Degree.Partition

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {f : ℕ → ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] {v : ℕ → V}

lemma tile_zero (k p : ℕ) (h : p ∉ block k) : weight k p = 0 :=
  by_contra fun e => h (weight_mem e)

lemma bands_sum {g : ℕ → ℝ} (hg : Summable g)
    (h0 : ∀ p, p < 2 → f p = 0) (hp : ∀ p, 0 ≤ f p)
    (h : ∀ k, (∑ p ∈ block k, weight k p * f p) ≤ g k) : Summable f := by
  have hn : 0 ≤ fun x : ℕ × ℕ => weight x.1 x.2 * f x.2 :=
    fun x => mul_nonneg (weight_nonneg _ _) (hp _)
  have ht : Summable (fun x : ℕ × ℕ => weight x.1 x.2 * f x.2) := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun k => summable_of_ne_finset_zero (s:=block k)
      (fun p hpk => by simp [tile_zero _ _ hpk]), ?_⟩
    apply Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun p => hn (k,p))) _ hg
    intro k
    rw [tsum_eq_sum (s:=block k) (fun p hpk => by simp [tile_zero _ _ hpk])]
    exact h k
  refine ht.prod_symm.prod.congr fun p => ?_
  change (∑' k, weight k p * f p) = f p
  by_cases h2 : 2 ≤ p
  · simpa using ((weight_hasSum h2).mul_right (f p)).tsum_eq
  · simp [h0 p (not_le.mp h2)]

lemma bands_eq (h : Summable (fun p => ‖v p‖)) (h0 : ∀ p, p < 2 → v p = 0) :
    (∑' k, ∑ p ∈ block k, weight k p • v p) = ∑' p, v p := by
  have ht (p : ℕ) : HasSum (fun k => weight k p * ‖v p‖) ‖v p‖ := by
    by_cases h2 : 2 ≤ p
    · simpa using (weight_hasSum h2).mul_right ‖v p‖
    · simp [h0 p (not_le.mp h2), hasSum_zero]
  have hu : Summable (Function.uncurry (fun p k => weight k p • v p)) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun x => norm_nonneg _)).mpr
    simp only [Function.uncurry_apply_pair, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg _ _)]
    exact ⟨fun p => (ht p).summable,h.congr fun p => (ht p).tsum_eq.symm⟩
  calc
    _ = ∑' k, ∑' p, weight k p • v p :=
      tsum_congr fun k => (tsum_eq_sum fun p hpk => by rw [tile_zero k p hpk,zero_smul]).symm
    _ = ∑' p, ∑' k, weight k p • v p := hu.tsum_comm
    _ = _ := by
      refine tsum_congr fun p => ?_
      by_cases h2 : 2 ≤ p
      · simpa using ((weight_hasSum h2).smul_const (v p)).tsum_eq
      · simp [h0 p (not_le.mp h2)]

end Degree
