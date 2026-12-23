import Degree.ClassPoints

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace CM

open Real

variable {T a : ℕ} {B : ℝ} {E : Curve}

def mass (T : ℕ) (B : ℝ) (u : Form) := B * (1 + T / (u.1:ℝ))

lemma stock_size (T : ℕ) (ha : 0 < a) : #(stock T a) ≤ 3*T^2 := by
  simp only [stock,card_product,card_singleton,one_mul, Int.card_Icc,Nat.card_Icc,
    Nat.add_sub_cancel]
  have hv : ((a:ℤ)+1- -(a:ℤ)).toNat ≤ 3*a := by omega
  calc
    _ ≤ 3*a * (T^2/a) := Nat.mul_le_mul_right _ hv
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

lemma stock_charge (hB : 0 ≤ B) (ha : a ∈ Icc 1 T) :
    (∑ u ∈ stock T a, mass T B u) ≤
      6*B*T^3 * (a:ℝ)⁻¹ := by
  obtain ⟨hp,hl⟩ := mem_Icc.mp ha
  have hv : (0:ℝ) < a := by exact_mod_cast hp
  have h : (a:ℝ) ≤ T := by exact_mod_cast hl
  have hj : (1:ℝ) ≤ T/a := (one_le_div hv).mpr h
  calc
    _ ≤ ∑ _u ∈ stock T a, (B*(2*(T/(a:ℝ)))) := by
        apply sum_le_sum
        intro u hu
        have hu' := mem_singleton.mp (mem_product.mp hu).1
        unfold mass
        rw [hu']
        apply mul_le_mul_of_nonneg_left _ hB
        linarith
    _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have hw : (#(stock T a) : ℝ) ≤ 3*(T:ℝ)^2 := by exact_mod_cast stock_size T hp
        exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans
          (le_of_eq (by rw [div_eq_mul_inv];ring))

lemma stock_total (hB : 0 ≤ B) (T : ℕ) :
    (∑ a ∈ Icc 1 T, ∑ u ∈ stock T a, mass T B u) ≤ 6*B*T^3*(1+log T) := by
  refine (sum_le_sum fun _ ha => stock_charge hB ha).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hv := harmonic_le_one_add_log T
  rw [harmonic_eq_sum_Icc] at hv
  push_cast at hv
  exact hv

lemma Points.total (C : Points E) (T : ℕ) :
    (∑ d ∈ Icc 1 (T^2), ∑ u ∈ C.classes d, mass T C.cost u) ≤
      6*C.cost*T^3*(1+log T) := by
  have hd : (↑(Icc 1 T : Finset ℕ) : Set ℕ).PairwiseDisjoint (stock T) := by
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact h ((mem_singleton.mp (mem_product.mp hu).1).symm.trans
      (mem_singleton.mp (mem_product.mp hv).1))
  refine le_trans ?_ (stock_total C.positive.le T)
  rw [← sum_biUnion (C.disjoint _),← sum_biUnion hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => ?_)
  · intro u hu
    obtain ⟨d,h1,h2⟩ := mem_biUnion.mp hu
    obtain ⟨ha,hb⟩ := mem_Icc.mp h1
    have h := fits hb (C.shape d ha u h2)
    exact mem_biUnion.mpr ⟨_,h⟩
  · unfold mass
    have := C.positive
    positivity

end CM

end Degree
