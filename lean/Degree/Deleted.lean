import Degree.TileCost

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

variable {E : Curve}

/-- Higher prime powers, removed primes and trace-zero primes. -/
def off (E : Curve) (n : ℕ) := IsPrimePow n ∧ ¬ E.Ord n

lemma off_bound (h : ThinSS E) :
    ∃ A > (0:ℝ), ∀ k, (∑ n ∈ block k with off E n, weight k n) ≤
      A*logCost k^2*dy k (3/4) := by
  obtain ⟨B,hb,hB⟩ := h
  let D : ℝ := 6+(6*E.conductor).primeFactors.card
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D+B,by positivity,fun k => ?_⟩
  have hc := lc_pos k
  let t := (block k).filter (off E)
  have hh : t ⊆ discard E k ∪ (goodBlock E k).filter E.SS := by
    intro n hn
    obtain ⟨hb',hp,hno⟩ := mem_filter.mp hn
    by_cases hg : E.Good n
    · have ht : E.tr n = 0 := by_contra fun h' => hno ⟨hg,h'⟩
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb',hg⟩,hg,ht⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hb',hp,hg⟩)
  have ht : (∑ n ∈ discard E k, weight k n) ≤ D*logCost k^2*dy k (3/4) := by
    calc
      _ ≤ ∑ _ ∈ discard E k, (1:ℝ) := sum_le_sum fun n _ => weight_le k n
      _ ≤ D*logCost k*dy k (1/2) := by simpa [D] using discard_size E k
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (le_self_pow₀ (lc_ge _) (by decide))
        hd.le) (dy_mono _ (by norm_num)) (dy_pos _ _).le (by positivity)
  rw [add_mul,add_mul]
  refine (sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => weight_nonneg _ _)).trans ?_
  refine le_trans ?_ (add_le_add ht (hB k))
  unfold massSS
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => weight_nonneg _ _)

def offCost (E : Curve) (σ : ℝ) (n : ℕ) := if off E n then costSeq σ n else 0

lemma off_sum (h : ThinSS E) {σ : ℝ} (hs : 3/4 < σ) : Summable (offCost E σ) := by
  obtain ⟨A,_,hb⟩ := off_bound h
  refine bands_sum ((dy_summable (show 3/4 - σ < 0 by linarith) 3).mul_left (2*A))
    (fun n hn => if_neg fun hh => ?_) (fun p => ?_) (fun k => ?_)
  · have := hh.1.one_lt
    omega
  · unfold offCost
    split
    · exact cost_nonneg _ _
    · exact le_rfl
  calc
    _ = ∑ n ∈ block k with off E n, weight k n * costSeq σ n := by
      simp only [offCost,sum_filter,mul_ite,mul_zero]
    _ ≤ (∑ n ∈ block k with off E n, weight k n) * (2*logCost k*dy k (-σ)) := by
      rw [sum_mul]
      refine sum_le_sum fun n hn => ?_
      have ht := (mem_filter.mp hn).1
      have := lc_pos k
      exact mul_le_mul_of_nonneg_left (mul_le_mul (block_log ht).2
        (tile_bound ht (by linarith)) (by positivity) (by positivity)) (weight_nonneg k n)
    _ ≤ _ := by
      have := lc_pos k
      have := dy_pos k (-σ)
      refine (mul_le_mul_of_nonneg_right (hb k) (by positivity)).trans ?_
      rw [sub_eq_add_neg,← dy_mul]
      exact le_of_eq (by ring)

end Degree
