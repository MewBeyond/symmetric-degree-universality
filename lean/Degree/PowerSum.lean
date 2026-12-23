import Degree.Harmony

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

lemma strong_sum {σ : ℝ} (hσ : 5/6 < σ) : Summable (strongCost σ) := by
  apply (summable_prod_of_nonneg (strong_nn σ)).mpr
  have h : Summable (fun n : ℕ => ((2:ℝ)^(1/2-σ))^n) :=
    summable_geometric_of_lt_one (by positivity)
      (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hp (p : ℕ) : Summable (fun n => strongCost σ (p,n)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [strongCost,Nat.add_one_ne_zero,↓reduceIte,Nat.add_sub_cancel] using
      h.mul_left (2*(p:ℝ)^(3*(1/2 - σ)))
  refine ⟨hp, ?_⟩
  have s := (summable_nat_rpow.mpr (show 1/2-2*σ < -1 by linarith)).mul_left 2
  have t := (summable_nat_rpow.mpr (show 3*(1/2 - σ) < -1 by linarith)).mul_left 2
  refine (s.add (t.mul_right (∑' n : ℕ, ((2:ℝ)^(1/2-σ))^n))).congr fun p => ?_
  rw [(hp p).tsum_eq_zero_add]
  simp [strongCost,tsum_mul_left]

variable {p : ℕ} {σ : ℝ} {s : ℂ} {E : Curve}

lemma harmonic_cut (hp : 2 ≤ p) (hσ : σ ≤ 0) (n r : ℕ) :
    ((p:ℝ)^σ)^(n+r) ≤ (p:ℝ)^(r*σ) * ((2:ℝ)^σ)^n := by
  rw [pow_add,mul_comm, mul_comm (r:ℝ), rpow_mul_natCast (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp) hσ) _) (by positivity)

lemma atom_weak (hp : 2 ≤ p) (hσ : 0 ≤ σ) (hs : σ ≤ s.re) (n : ℕ) :
    ‖atom p s‖^(n+2) ≤ weakCost σ (p,n) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (atom_at (by omega) hs) _).trans ?_
  simpa only [Nat.cast_ofNat, mul_neg, neg_mul,weakCost] using
    harmonic_cut hp (neg_nonpos.mpr hσ) n 2

lemma atom_strong (ho : E.Ord p) (hσ : 5/6 < σ) (hs : σ ≤ s.re) (n : ℕ) :
    |sin (((n+2:ℕ):ℝ) * E.θ p)|⁻¹ * ‖atom p s‖^(n+2) ≤ strongCost σ (p,n) := by
  have hp := ho.1.1.two_le
  have hv := ho.1.pp
  have hs' := atom_at ho.1.1.pos hs
  cases n with
  | zero =>
    simp only [Nat.zero_add,Nat.cast_ofNat,strongCost,↓reduceIte]
    refine (mul_le_mul ho.second (pow_le_pow_left₀ (norm_nonneg _) hs' 2)
      (by positivity) (by positivity)).trans ?_
    rw [sqrt_eq_rpow,← rpow_mul_natCast hv.le,mul_assoc,← rpow_add hv]
    exact le_of_eq (by push_cast; ring_nf)
  | succ n =>
    refine (mul_le_mul (ho.harmonic (by omega : 0 < n+1+2)).2
      (pow_le_pow_left₀ (norm_nonneg _) hs' _) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc,← mul_pow,sqrt_eq_rpow,← rpow_add hv,← sub_eq_add_neg]
    simpa only [strongCost,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
      Nat.cast_ofNat,mul_assoc] using
      mul_le_mul_of_nonneg_left (harmonic_cut hp (by linarith : 1/2-σ ≤ 0) n 3)
        (by norm_num : (0:ℝ) ≤ 2)

end Degree
