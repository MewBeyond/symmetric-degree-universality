import Degree.Mesh

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma mesh_cross {D a b : ℕ} (ha : a < D) (hb : b < D) :
    (∑ k ∈ range D, (mesh D k:ℂ)^a * conj ((mesh D k:ℂ)^b)) =
      if a = b then (D:ℂ) else 0 := by
  have hs (j l : ℕ) (h : l < j) (hj : j < D) :
      (∑ k ∈ range D, (mesh D k:ℂ)^j * conj ((mesh D k:ℂ)^l)) = 0 := by
    rw [← mesh_mode (D:=D) (Nat.sub_pos_of_lt h) (show j-l < D by omega)]
    refine sum_congr rfl fun k _ => ?_
    calc
      _ = (mesh D k:ℂ)^(j-l) * ((mesh D k:ℂ)^l * conj ((mesh D k:ℂ)^l)) := by
        rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h.le]
      _ = _ := by rw [circle_conj,mul_one]
  rcases lt_trichotomy a b with h|h|h
  · rw [if_neg h.ne,← map_zero (starRingEnd ℂ),← hs b a h hb,map_sum]
    exact sum_congr rfl fun k _ => by rw [map_mul,starRingEnd_self_apply,mul_comm]
  · subst b; simp_rw [circle_conj];simp
  · rw [if_neg h.ne',hs a b h ha]

lemma mesh_re {D a : ℕ} (ha : 0 < a) (hd : a < D) (c : ℂ) :
    (∑ k ∈ range D, (c * (mesh D k:ℂ)^a).re) = 0 := by
  rw [← Complex.re_sum,← mul_sum,mesh_mode ha hd,mul_zero,Complex.zero_re]

lemma mesh_extract {D a b : ℕ} (ha : a < D) (hb : b < D) (h : 0 < a+b)
    (hd : a+b < D) (c : ℂ) :
    (∑ k ∈ range D, (↑((c*(mesh D k:ℂ)^a).re) : ℂ) * conj ((mesh D k:ℂ)^b)) =
      if a = b then c*D/2 else 0 := by
  have h1 (z : ℂ) :
      (↑((c*z^a).re) : ℂ) * conj (z^b) =
      (c * (z^a * conj (z^b)) + conj c * conj (z^(a+b)))/2 := by
    have hr : ((c*z^a).re:ℂ) = (c*z^a+conj (c*z^a))/2 := by
      rw [Complex.add_conj];push_cast;ring
    rw [hr,pow_add,map_mul,map_mul (starRingEnd ℂ) (z^a)]
    ring
  simp_rw [h1]
  rw [← sum_div,sum_add_distrib,← mul_sum,← mul_sum,mesh_cross ha hb,
    ← map_sum,mesh_mode h hd,map_zero]
  split <;> simp

end Degree
