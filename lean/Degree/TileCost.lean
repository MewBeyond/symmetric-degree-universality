import Degree.Tiles
import Degree.Envelope

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
variable {E : Curve} {σ : ℝ}

lemma tile_bound {k p : ℕ} (hp : p ∈ block k) (hs : 0 ≤ σ) :
    (p:ℝ)^(-σ) ≤ dy k (-σ) := by
  rw [dy_scale k (-σ)]
  exact rpow_le_rpow_of_nonpos (dy_pos _ _) (block_le hp).1 (neg_nonpos.mpr hs)

lemma block_sqrt {k p : ℕ} (h : p ∈ block k) : √p ≤ 2 * dy k (1/2) := by
  rw [← dy_sqrt,← sqrt_sq (by norm_num : (0:ℝ) ≤ 2),← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  norm_num
  exact (block_le h).2

def spikeCost (E : Curve) (σ : ℝ) (p : ℕ) :=
  if E.SS p then (p:ℝ)^(-σ) else 0

lemma spike_sum (h : ThinSS E) (hs : 3/4 < σ) : Summable (spikeCost E σ) := by
  obtain ⟨B,_,hb⟩ := h
  refine bands_sum ((dy_summable (show 3/4 - σ < 0 by linarith) 2).mul_left B)
    (fun p hp => if_neg fun hn => by have := hn.1.large; omega)
    (fun p => by unfold spikeCost; split <;> positivity) ?_
  intro k
  calc
    _ = ∑ p ∈ goodBlock E k with E.SS p, weight k p * (p:ℝ)^(-σ) := by
      simp only [spikeCost,mul_ite,mul_zero,goodBlock,filter_filter,sum_filter]
      exact sum_congr rfl fun p _ => by split_ifs with hp hq <;> simp_all [Curve.SS]
    _ ≤ massSS E k * dy k (-σ) := by
      unfold massSS
      rw [sum_mul]
      exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (tile_bound (mem_filter.mp (mem_filter.mp hp).1).1 (by linarith)) (weight_nonneg _ _)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (hb k) (dy_pos k (-σ)).le).trans ?_
      rw [mul_assoc,dy_mul]
      exact le_of_eq (by rw [sub_eq_add_neg]; ring)

def bodyCost (E : Curve) (σ : ℝ) (p : ℕ) :=
  if E.Ord p then |sin (E.θ p)|⁻¹ * (p:ℝ)^(-σ) else 0

lemma body_nn (E : Curve) (σ : ℝ) (p : ℕ) : 0 ≤ bodyCost E σ p := by
  unfold bodyCost
  split <;> positivity

lemma body_square (h : MassInv E) (hs : 3/4 < σ) :
    Summable fun p => bodyCost E σ p ^ 2 := by
  obtain ⟨B,hB,hb⟩ := h
  refine bands_sum ((dy_summable (show 3/2 - 2*σ < 0 by linarith) 0).mul_left (4*B))
    (fun p hp => by
      have hn : ¬ E.Ord p := fun hn => by have := hn.1.large; omega
      simp [bodyCost,hn]) (fun _ => sq_nonneg _) ?_
  intro k
  calc
    _ = ∑ p ∈ ordBlock E k, weight k p * (|sin (E.θ p)|⁻¹ * (p:ℝ)^(-σ))^2 := by
      simp only [bodyCost,ordBlock,sum_filter,ite_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,mul_ite,mul_zero]
    _ ≤ (∑ p ∈ ordBlock E k, weight k p * |sin (E.θ p)|⁻¹) *
        (4*dy k (1/2) * dy k (-σ)^2) := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ht,ho⟩ := mem_filter.mp hp
      have hsin := ho.1.inv_sin.trans (show 2*√p ≤ 4*dy k (1/2) by
        linarith [block_sqrt ht])
      rw [mul_pow,sq (|_|⁻¹),← mul_assoc,← mul_assoc,← mul_assoc]
      have := weight_nonneg k p
      have := dy_pos k (1/2)
      gcongr
      exact tile_bound ht (by linarith)
    _ ≤ _ := by
      have := dy_pos k (1/2)
      refine (mul_le_mul_of_nonneg_right (hb k) (by positivity)).trans ?_
      rw [pow_zero,one_mul,dy_pow,show 3/2-2*σ=1+(1/2+ -σ*(2:ℕ)) by push_cast; ring,
        ← dy_mul,← dy_mul]
      exact le_of_eq (by ring)

lemma body_sum (h : MassInv E) (hs : 1 < σ) :
    Summable (bodyCost E σ) := by
  obtain ⟨B,hB,hb⟩ := h
  refine bands_sum ((dy_summable (show 1 - σ < 0 by linarith) 0).mul_left B)
    (fun p hp => if_neg fun hn => by have := hn.1.large; omega) (body_nn _ _) ?_
  intro k
  calc
    _ = ∑ p ∈ ordBlock E k, weight k p * |sin (E.θ p)|⁻¹ * (p:ℝ)^(-σ) := by
      simp only [bodyCost,ordBlock,sum_filter,mul_ite,mul_zero,mul_assoc]
    _ ≤ (∑ p ∈ ordBlock E k, weight k p * |sin (E.θ p)|⁻¹) * dy k (-σ) := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (tile_bound (mem_filter.mp hp).1 (by linarith)) ?_
      have := weight_nonneg k p
      positivity
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (hb k) (dy_pos _ _).le).trans ?_
      rw [mul_assoc,dy_mul,pow_zero,one_mul,sub_eq_add_neg]

end Degree
