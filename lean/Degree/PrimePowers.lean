import Degree.Completion
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def higher (k : ℕ) : Finset ℕ :=
  (block k).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)

lemma higher_pair {p j k : ℕ} (hp : p.Prime) (hj : 2 ≤ j) (hb : p^j ∈ block k) :
    p ∈ Icc 1 ⌊2*dy k (1/2)⌋₊ ∧ j ∈ range (k+3) := by
  have ht := (mem_Icc.mp hb).2
  have he : 2^j ≤ (2:ℕ)^(k+2) := by
    refine le_trans (Nat.pow_le_pow_left hp.two_le _) (ht.trans ?_)
    exact le_of_eq (by rw [pow_add];ring)
  have hv : j ≤ k+2 := (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp he
  refine ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor ?_⟩,mem_range.mpr (by omega)⟩
  have hu : (p:ℝ)^2 ≤ 4*dy k 1 := by
    rw [dy_one]
    exact_mod_cast (Nat.pow_le_pow_right hp.pos hj).trans ht
  rw [← dy_sqrt]
  nlinarith [Real.sq_sqrt (dy_pos k 1).le, Real.sqrt_nonneg (dy k 1)]

lemma higher_size (k : ℕ) :
    (#(higher k):ℝ) ≤ 6 * logCost k * dy k (1/2) := by
  let t := Icc 1 ⌊2*dy k (1/2)⌋₊ ×ˢ range (k+3)
  have hs : higher k ⊆ t.image (fun r => r.1 ^ r.2) := by
    intro n hn
    obtain ⟨hb,hpow,hne⟩ := mem_filter.mp hn
    obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hu : 2 ≤ j := by
      by_contra! hz
      exact hne (by simpa [show j=1 by omega] using hp)
    exact mem_image.mpr ⟨(p,j),mem_product.mpr (higher_pair hp hu hb),rfl⟩
  have ht : (#(higher k):ℝ) ≤ #t := by exact_mod_cast (card_le_card hs).trans card_image_le
  unfold t at ht
  rw [card_product,Nat.card_Icc,card_range,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add] at ht
  have hp := dy_pos k (1/2)
  have hv := Nat.floor_le (by positivity : 0 ≤ 2*dy k (1/2))
  unfold logCost
  norm_num at ht
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

def discard (E : Curve) (k : ℕ) :=
  (block k).filter (fun n => IsPrimePow n ∧ ¬ E.Good n)

lemma discard_size (E : Curve) (k : ℕ) :
    (#(discard E k):ℝ) ≤ (6 + (6*E.conductor).primeFactors.card) * logCost k * dy k (1/2) := by
  let B := (6*E.conductor).primeFactors
  have hs : discard E k ⊆ higher k ∪ B := by
    intro n hh
    obtain ⟨hb,hp,hg⟩ := mem_filter.mp hh
    by_cases hn : n.Prime
    · have hd : n ∣ 6*E.conductor := Classical.byContradiction fun h => hg ⟨hn,h⟩
      have := E.conductor_pos
      exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hn,hd,by positivity⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,hp,hn⟩)
  have ht : (#(discard E k):ℝ) ≤ #(higher k) + (#B:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hv := one_le_mul_of_one_le_of_one_le (lc_ge k) (dy_ge k (by norm_num : (0:ℝ)≤1/2))
  change _ ≤ (6+(#B:ℝ)) * _ * _
  linarith [higher_size k, mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (#B))]

end Degree
