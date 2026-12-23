import Degree.Envelope
import Degree.Balance
import Degree.Supersingular

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real Angles

def ordinary (E : Curve) (k d : ℕ) (s : ℂ) :=
  ∑ p ∈ ordBlock E k, (weight k p * atom p s) * (charE d (E.θ p) : ℂ)

def spikeSum (E : Curve) (k : ℕ) (s : ℂ) :=
  ∑ p ∈ goodBlock E k with E.SS p, weight k p * atom p s

lemma first_split (E : Curve) (k d : ℕ) (s : ℂ) :
    first E k d s = ordinary E k d s + (-1:ℂ)^d * spikeSum E k s := by
  have ht : (goodBlock E k).filter (fun p => ¬ E.SS p) = ordBlock E k := by
    apply Finset.ext
    intro n
    simp only [goodBlock,ordBlock,mem_filter,Curve.SS,Curve.Ord]
    tauto
  unfold first
  rw [← sum_filter_add_sum_filter_not _ E.SS,ht,add_comm]
  unfold ordinary spikeSum
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2.first]
  push_cast
  ring

lemma spike_bound {σ : ℝ} (hσ : 0 ≤ σ) {s : ℂ} (hs : σ ≤ s.re) (E : Curve) (k : ℕ) :
    ‖spikeSum E k s‖ ≤ massSS E k * dy k (-σ) := by
  unfold spikeSum massSS
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [norm_mul, Complex.norm_of_nonneg (weight_nonneg k p)]
  exact mul_le_mul_of_nonneg_left (atom_dy (mem_filter.mp (mem_filter.mp hp).1).1 hσ hs)
    (weight_nonneg _ _)

def farCoeff (E : Curve) (k : ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if E.Ord p ∧ ¬CM.nearEdge E k p then weight k p * atom p s else 0

lemma far_major (E : Curve) (k : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) {s : ℂ} (hs : σ ≤ s.re)
    {p : ℕ} (hp : p ∈ goodBlock E k) :
    ‖farCoeff E k s p‖ * |sin (E.θ p)|⁻¹ ≤
      64*dy k (-σ)*envelope (weight k) E.θ (k/3) p := by
  have hw := weight_nonneg k p
  have h0 := dy_pos k (-σ)
  unfold farCoeff
  split_ifs with hx
  · rw [norm_mul, Complex.norm_of_nonneg hw]
    unfold envelope
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (atom_dy (mem_filter.mp hp).1 hσ hs) hw)
      (W_cover _ (not_lt.mp hx.2)) (by positivity) (by positivity)).trans (le_of_eq (by ring))
  rw [norm_zero,zero_mul]
  exact mul_nonneg (by positivity) (env_pos _ _ _)

theorem near_bound {E : Curve} (C : CM.Points E) (k d : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖ordinary E k d s - sample (goodBlock E k) E.θ (farCoeff E k s) d‖ ≤
      24576*C.cost*dy k (5/6-σ) := by
  have ho : (goodBlock E k).filter E.Ord = ordBlock E k := by
    ext p
    simp only [mem_filter,goodBlock,Curve.Ord,ordBlock]
    tauto
  have he : sample (goodBlock E k) E.θ (farCoeff E k s) d =
      ∑ p ∈ ordBlock E k with ¬CM.nearEdge E k p,
        (weight k p * atom p s) * (charE d (E.θ p) : ℂ) := by
    rw [sample,← ho,filter_filter,sum_filter]
    exact sum_congr rfl (fun p _ => by unfold farCoeff;split_ifs <;> simp)
  rw [he,ordinary, ← sum_filter_add_sum_filter_not _ (CM.nearEdge E k),add_sub_cancel_right]
  rw [sub_eq_add_neg,← dy_mul,← mul_assoc]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (C.close k)
    (dy_pos k (-σ)).le))
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hb,hp⟩ := mem_filter.mp (mem_filter.mp hp).1
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (weight_nonneg k p),Complex.norm_real,
    Real.norm_eq_abs,mul_comm (|sin (E.θ p)|⁻¹)]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (weight_le _ _)).trans
    (atom_dy hb hσ hs)) (charE_inv hp.1.sine.ne' d) (abs_nonneg _) (dy_pos _ _).le

end Degree
