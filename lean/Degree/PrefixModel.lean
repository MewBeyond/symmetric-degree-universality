import Degree.AlmostSure
import Degree.Head

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

def tiles (k : ℕ) : Finset Pair := range k ×ˢ range k

lemma tiles_hold (k : ℕ) : Holds (tiles k) k :=
  fun _ hu => mem_range.mp (mem_product.mp hu).1

lemma tiles_tend : Tendsto tiles atTop atTop := by
  refine tendsto_atTop.mpr (fun U => ?_)
  filter_upwards [eventually_gt_atTop (U.sup Prod.fst),eventually_gt_atTop (U.sup Prod.snd)]
    with k ha hb
  exact fun _ hu => mem_product.mpr ⟨mem_range.mpr ((le_sup (f:=Prod.fst) hu).trans_lt ha),
    mem_range.mpr ((le_sup (f:=Prod.snd) hu).trans_lt hb)⟩

namespace Arena
variable {E : Curve} {A : Arena} {J : Finset Line} {e : ℕ}

lemma block_prefix (A : Arena) (E : Curve) (J : Finset Line) (e k : ℕ) (z : Dials) :
    ∑ i ∈ range k, A.randomBlock E J e i z =
      A.middle E J e k 0 (limitAt k) z := by
  let Q := band E 0 (limitAt k) ∪ {limitAt k}
  have ht (i : ℕ) (hi : i ∈ range k) :
      A.randomBlock E J e i z =
        ∑ p ∈ Q, weight i p • A.beam E J e p (z p) := by
    refine sum_subset ?_ ?_
    · intro p hp
      obtain ⟨hb,ho⟩ := mem_filter.mp hp
      have hh : p ≤ limitAt k := calc
        p ≤ 4*2^i := (mem_Icc.mp hb).2
        _ = 2*2^(i+1) := by ring
        _ ≤ 2*2^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))
      rcases lt_or_eq_of_le hh with h|h
      · exact mem_union_left _ (band_mem.mpr ⟨⟨Nat.zero_le _,h⟩,ho⟩)
      · exact mem_union_right _ (mem_singleton.mpr h)
    · intro p hp hn
      suffices weight i p = 0 by rw [this,zero_smul]
      rcases mem_union.mp hp with hb|hb
      · exact by_contra fun he => hn (mem_filter.mpr ⟨weight_mem he,(band_mem.mp hb).2⟩)
      · rw [mem_singleton.mp hb]
        apply weight_high
        rw [show 4*2^i=2*2^(i+1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))
  rw [sum_congr rfl ht,sum_comm,middle]
  have he (p : ℕ) (hp : p ∈ Q) : 2 ≤ p := by
    rcases mem_union.mp hp with h|h
    · exact (band_mem.mp h).2.1.1.two_le
    · rw [mem_singleton.mp h,limitAt]
      exact Nat.le_mul_of_pos_right _ (by positivity)
  simp_rw [← sum_smul]
  rw [sum_congr rfl (fun p hp => congrArg (· • A.beam E J e p (z p))
    (weight_sum k (he p hp)))]
  exact (sum_subset subset_union_left (fun p hp hn => by
    rw [mem_singleton.mp ((mem_union.mp hp).resolve_left hn),limitAt,cutoff_zero le_rfl]
    exact zero_smul _ _)).symm

end Arena

end Degree
