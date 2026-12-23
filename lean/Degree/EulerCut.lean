import Degree.PrimePowers
import Degree.Smooth

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

lemma atom_uniform {k n : ℕ} {s : ℂ} {R : ℝ} (h : n ∈ block k) (hs : ‖s‖ ≤ R) :
    ‖atom n s‖ ≤ exp (R*log 4)*dy k (-s.re) := by
  have hv := (block_le h).2
  have hp := dy_pos k 1
  have ht := log_le_log (hp.trans_le (block_le h).1) hv
  rw [log_mul (by norm_num) hp.ne', dy_log,one_mul] at ht
  have hu := (block_log h).1
  have hb : -s.re ≤ R := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hs)
  have hr := (norm_nonneg _).trans hs
  rw [atom_exp_norm,dy, rpow_def_of_pos (by norm_num),← exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left ht hr, mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hu)]

def first (E : Curve) (k d : ℕ) (s : ℂ) :=
  ∑ p ∈ goodBlock E k, (weight k p * atom p s) * (charE d (E.θ p) : ℂ)

variable {E : Curve} {F : Completion} {d k : ℕ} {s : ℂ}

lemma remove_pp (g : ClassicalData E F) (hd : 0 < d) (k : ℕ) (s : ℂ) :
    smooth k s (F.coef d) = first E k d s +
      ∑ n ∈ discard E k, F.coef d n * (weight k n * atom n s) := by
  unfold smooth first goodBlock discard
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : E.Good n
  · have hv := g.good d hd n hn 1 (by decide)
    rw [pow_one, Nat.cast_one,one_mul, Nat.cast_one,div_one] at hv
    rw [hv, if_pos hn,if_neg (by simp [hn]), add_zero, mul_comm]
  by_cases hp : IsPrimePow n
  · rw [if_neg hn,if_pos ⟨hp,hn⟩,zero_add]
  rw [if_neg hn,if_neg (by simp [hp]),g.support d hd n hp,zero_mul,zero_add]

lemma remove_cost (g : ClassicalData E F) (hd : 0 < d) {R : ℝ} (hs : ‖s‖ ≤ R) (k : ℕ) :
    ‖∑ n ∈ discard E k, F.coef d n * (weight k n * atom n s)‖ ≤
    ((6 + (6*E.conductor).primeFactors.card)*exp (R*log 4))*
    dim d * height d * logCost k * dy k (1/2-s.re) := by
  let C := exp (R*log 4)
  have hc : 0 < C := exp_pos _
  have hm := dim_pos d
  have hj := height_ge d
  have hu := dy_pos k (-s.re)
  have hv (n) (hn : n ∈ discard E k) :
      ‖F.coef d n * (weight k n * atom n s)‖ ≤ dim d * (C * dy k (-s.re)) := by
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg (weight_nonneg k n)]
    exact mul_le_mul (g.unitarity _ hd n)
      ((mul_le_of_le_one_left (norm_nonneg _) (weight_le _ _)).trans
        (atom_uniform (mem_filter.mp hn).1 hs)) (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)) hm.le
  refine (norm_sum_le _ _).trans ((sum_le_sum hv).trans ?_)
  rw [sum_const,nsmul_eq_mul,sub_eq_add_neg,← dy_mul]
  refine (mul_le_mul_of_nonneg_right (discard_size E k) (by positivity)).trans ?_
  have hl := lc_pos k
  have hb := dy_pos k (1/2)
  refine (le_mul_of_one_le_right (by positivity) hj).trans (le_of_eq ?_)
  unfold C
  ring

end Degree
