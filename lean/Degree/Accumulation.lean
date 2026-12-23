import Degree.Logarithm

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def ordWave (E : Curve) (d p : ℕ) (s : ℂ) :=
  if E.Ord p then atom p s * (charE d (E.θ p) : ℂ) else 0

lemma ordWave_cost (E : Curve) (d p : ℕ) {s : ℂ} {σ : ℝ} (hs : σ ≤ s.re) :
    ‖ordWave E d p s‖ ≤ bodyCost E σ p := by
  unfold ordWave bodyCost
  split
  next ho =>
    rw [norm_mul,Complex.norm_real,norm_eq_abs,mul_comm]
    exact mul_le_mul (charE_inv ho.1.sine.ne' _) (atom_at ho.1.1.pos hs)
      (norm_nonneg _) (by positivity)
  next => exact (norm_zero (E:=ℂ)).le

def limitAt (k : ℕ) := 2*2^k

lemma ord_to_cutoff (E : Curve) (d b : ℕ) (s : ℂ) :
    ∑ k ∈ range b, ordinary E k d s =
      ∑ p ∈ range (limitAt b), cutoff b p * ordWave E d p s := by
  have hx (k : ℕ) (hk : k ∈ range b) : block k ⊆ range (limitAt b) ∪ {limitAt b} := by
    intro p hp
    have hp' : p ≤ limitAt b := calc
      p ≤ 4*2^k := (mem_Icc.mp hp).2
      _ = 2*2^(k+1) := by ring
      _ ≤ 2*2^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (mem_range.mp hk))
    exact mem_union.mpr ((lt_or_eq_of_le hp').imp mem_range.mpr mem_singleton.mpr)
  have ht (k : ℕ) (hk : k ∈ range b) :
      ordinary E k d s = ∑ p ∈ range (limitAt b), weight k p * ordWave E d p s := by
    calc
      _ = ∑ p ∈ block k, weight k p * ordWave E d p s := by
        simp [ordinary,ordBlock,sum_filter,ordWave,mul_assoc]
      _ = ∑ p ∈ range (limitAt b) ∪ {limitAt b}, weight k p * ordWave E d p s :=
        sum_subset (hx k hk) (fun p _ hp => by rw [tile_zero _ _ hp]; simp)
      _ = _ := by
        refine (sum_subset subset_union_left (fun p hp hn => ?_)).symm
        have e := mem_singleton.mp ((mem_union.mp hp).resolve_left hn)
        subst p
        have hw := weight_high (k:=k) (p:=limitAt b) (by
          unfold limitAt
          rw [show 4*2^k=2*2^(k+1) by ring]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (mem_range.mp hk)))
        simp [hw]
  rw [sum_congr rfl ht,sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  by_cases h : E.Ord p
  · rw [← sum_mul,← Complex.ofReal_sum,weight_sum _ h.1.1.two_le]
  · simp [ordWave,h]

lemma ord_normal_main {E : Curve} (h : SmoothPrime E) {d : ℕ} (hd : 0 < d) :
    Normal (3/4) (fun k => ordinary E k d) := by
  intro σ R hσ hr
  obtain ⟨u,hu,h1⟩ := h.normal hd σ R (by linarith) hr
  obtain ⟨v,hv,h2⟩ := h.spike.normal σ R hσ hr
  refine ⟨_,hu.add hv,fun k z hz hR => ?_⟩
  change ‖ordinary E k d z‖ ≤ u k + v k
  rw [show ordinary E k d z = first E k d z - (-1:ℂ)^d*spikeSum E k z by
    rw [first_split]; ring]
  refine (norm_sub_le _ _).trans (add_le_add (h1 _ _ hz hR) ?_)
  simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using
    (h2 k _ hz hR)

end Degree
