import Degree.Partition

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def half (σ : ℝ) := {s : ℂ | σ < s.re}

lemma open_half (σ : ℝ) : IsOpen (half σ) :=
  isOpen_lt continuous_const Complex.continuous_re

lemma convex_half (σ : ℝ) : Convex ℝ (half σ) := by
  intro x hx y hy a b ha hb hab
  change σ < (a • x + b • y).re
  change σ < x.re at hx
  change σ < y.re at hy
  simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · subst a; simp_all
  · nlinarith [mul_lt_mul_of_pos_left hx h,mul_le_mul_of_nonneg_left hy.le hb,congrArg (· * σ) hab]

/-- The entire exponential with its logarithm fixed on the positive axis. -/
def atom (n : ℕ) (s : ℂ) : ℂ := Complex.exp (-((log n:ℝ):ℂ) * s)

lemma atom_entire (n : ℕ) : Differentiable ℂ (atom n) := by
  unfold atom
  fun_prop

lemma atom_add (n : ℕ) (s t : ℂ) : atom n (s+t) = atom n s * atom n t := by
  simp only [atom,mul_add,Complex.exp_add]

lemma atom_power (n r : ℕ) (s : ℂ) : atom n s ^ r = atom (n^r) s := by
  rw [atom,atom, ← Complex.exp_nat_mul,Nat.cast_pow,log_pow]
  push_cast
  ring_nf

lemma atom_conj (n : ℕ) (s : ℂ) : atom n (conj s) = conj (atom n s) := by
  simp only [atom,← Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal]

lemma atom_exp_norm (n : ℕ) (s : ℂ) : ‖atom n s‖ = exp (log n * (-s.re)) := by
  rw [atom, Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im]
  congr 1
  ring

lemma atom_norm {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖atom n s‖ = (n:ℝ)^(-s.re) := by
  rw [atom_exp_norm, rpow_def_of_pos (by positivity)]

lemma atom_at {n : ℕ} (hn : 0 < n) {s : ℂ} {σ : ℝ} (hs : σ ≤ s.re) :
    ‖atom n s‖ ≤ (n:ℝ)^(-σ) := by
  rw [atom_norm hn]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg hs)

lemma atom_dy {n k : ℕ} (hn : n ∈ block k) {s : ℂ} {σ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ s.re) :
    ‖atom n s‖ ≤ dy k (-σ) := by
  have hp := (block_le hn).1
  have hv := dy_pos k 1
  rw [dy_scale,rpow_neg hv.le]
  refine (atom_at (by exact_mod_cast hv.trans_le hp) h).trans ?_
  rw [rpow_neg (by positivity : (0:ℝ)≤n)]
  exact inv_anti₀ (by positivity) (rpow_le_rpow hv.le hp h0)

lemma atom_deriv (n : ℕ) (s : ℂ) :
    HasDerivAt (atom n) (-(log n:ℝ) * atom n s) s := by
  convert ((hasDerivAt_id' s).const_mul (-((log n:ℝ):ℂ))).cexp using 1
  unfold atom
  ring

end Degree
