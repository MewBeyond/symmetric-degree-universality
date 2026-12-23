import Degree.Sampling

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Law

variable {D : ℕ} {P : Type} [Fintype P] {μ : P → Law D} {f : P → Fin D → ℝ}

lemma expand_square (r : P → ℝ) (z : P → ℂ) :
    ‖∑ p, (r p : ℂ)*z p‖^2 =
    ∑ p, ∑ q, (r p * r q) * (z p * conj (z q)).re := by
  rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,map_sum,
    sum_mul,Complex.re_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  simp [Complex.mul_re,Complex.mul_im]
  ring

variable [DecidableEq P]

lemma diagonal (hf : ∀ p, (μ p).avg (f p) = 0) (z : P → ℂ) (p : P) :
    (∑ x : P → Fin D, weight μ x * ∑ q, (f p (x p)*f q (x q)) * (z p * conj (z q)).re) =
    ∑ x : P → Fin D, weight μ x * (|f p (x p)| * ‖z p‖)^2 := by
  simp_rw [mul_sum]
  rw [sum_comm,sum_eq_single p]
  · refine sum_congr rfl (fun x _ => ?_)
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,mul_pow,sq_abs,sq (f p _)]
  · intro q _ hq
    simp_rw [← mul_assoc _ _ (z p * conj (z q)).re]
    rw [← sum_mul,cross μ hf (Ne.symm hq),zero_mul]
  · simp

lemma variance (hf : ∀ p, (μ p).avg (f p) = 0) (z : P → ℂ) {B : P → ℝ}
    (hb : ∀ p k, |f p k| * ‖z p‖ ≤ B p) :
    ∑ x : P → Fin D, weight μ x * ‖∑ p, (f p (x p):ℂ) * z p‖^2 ≤ ∑ p, (B p)^2 := by
  simp_rw [show ∀ x : P → Fin D, ‖∑ p, (f p (x p):ℂ) * z p‖^2 = _ from
    fun x => expand_square (fun p => f p (x p)) z,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  simp_rw [← mul_sum]
  rw [diagonal hf z p]
  apply le_trans (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (hb p (x p)) 2) (weight_nn μ x)))
  rw [← sum_mul,total,one_mul]

end Law

end Degree
