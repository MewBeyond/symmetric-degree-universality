import Degree.Primary

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def primeWave (E : Curve) (d p : ℕ) (s : ℂ) :=
  if E.Good p then atom p s * (charE d (E.θ p) : ℂ) else 0

lemma prime_wave_norm (E : Curve) (d p : ℕ) (s : ℂ) :
    ‖primeWave E d p s‖ ≤ dim d * (p:ℝ)^(-s.re) := by
  have := dim_pos d
  unfold primeWave
  split
  next h =>
    rw [norm_mul,atom_norm h.1.pos,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (charE_bound _ _) (by positivity)
  next => rw [norm_zero]; positivity

theorem primary_germ (E : Curve) (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    primary E d s = ∑' p, primeWave E d p s := by
  have ht : Summable fun p => ‖primeWave E d p s‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => prime_wave_norm _ _ _ _)
      ((summable_nat_rpow.mpr (show -s.re < -1 by linarith)).mul_left _)
  rw [← bands_eq ht (fun p hp => if_neg fun hn => by have := hn.large; omega)]
  exact tsum_congr fun k => by
    simp [first,goodBlock,primeWave,sum_filter,Complex.real_smul,mul_assoc]

end Degree
