import Degree.Character

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-! Unnormalised triangular kernels, both at phase differences and at angles. -/

open Real

def tri (M : ℕ) (x : ℝ) : ℝ := ‖∑ j ∈ range M, cis (j*x)‖^2

lemma tri_pos (M : ℕ) (x : ℝ) : 0 ≤ tri M x := sq_nonneg _

lemma tri_complex (M : ℕ) (x : ℝ) :
    (tri M x : ℂ) = ∑ i ∈ range M, ∑ j ∈ range M, cis (((i:ℝ)-j)*x) := by
  simp only [tri, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul, mul_sum, sub_mul,
    cis_sub]
  exact sum_comm

lemma tri_cos (M : ℕ) (x : ℝ) :
    tri M x = ∑ i ∈ range M, ∑ j ∈ range M, cos (((i:ℝ)-j)*x) := by
  simpa only [Complex.ofReal_re, Complex.re_sum, cis_re] using congrArg Complex.re (tri_complex M x)

lemma tri_step (M : ℕ) (x : ℝ) : tri (M+1) (2*x) = tri M (2*x) + charE M x := by
  have hs : ∑ j ∈ range M, cos (((M:ℝ)-j)*(2*x)) =
      ∑ j ∈ range M, cos (2*(j+(1:ℝ))*x) := by
    rw [← sum_range_reflect (fun j => cos (2*((j:ℝ)+1)*x)) M]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring_nf
  have hs' : ∑ i ∈ range M, cos (((i:ℝ)-M)*(2*x)) =
      ∑ j ∈ range M, cos (2*(j+(1:ℝ))*x) := by
    refine Eq.trans ?_ hs
    exact sum_congr rfl fun i _ => by rw [← neg_sub,neg_mul,cos_neg]
  rw [tri_cos, tri_cos, sum_range_succ]
  simp only [sum_range_succ, sum_add_distrib, sub_self, zero_mul, cos_zero, hs, hs', charE]
  ring

lemma tri_char (M : ℕ) (x : ℝ) :
    tri M (2*x) = ∑ j ∈ range M, charE j x := by
  induction M with
  | zero => simp [tri]
  | succ M ih => rw [tri_step, ih, sum_range_succ]

lemma tri_sine (M : ℕ) (x : ℝ) :
    sin x ^ 2 * tri M (2*x) = sin (M*x)^2 := by
  induction M with
  | zero => simp [tri]
  | succ M ih =>
    rw [tri_step, mul_add, ih, sq (sin x), mul_assoc, charE_sin]
    push_cast
    have h := two_mul_sin_mul_sin x (dim M*x)
    rw [show x-dim M*x= -(2*((M:ℝ)*x)) by unfold dim; ring, cos_neg,
      show x+dim M*x = 2*(((M:ℝ)+1)*x) by unfold dim;ring] at h
    rw [sin_sq_eq_half_sub,sin_sq_eq_half_sub]
    linarith

end Degree
