import Degree.Laplace

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real MeasureTheory
namespace Scalar

def front (k n : ℕ) (s : ℂ) :=
  (twoPi:ℂ)⁻¹ * log n * (Complex.exp ((2-s)*base k) * atom n 2)

lemma shift_exp (k n : ℕ) (s : ℂ) (t : ℝ) :
    Complex.exp ((2+t*Complex.I-s)*base k) * atom n (2+t*Complex.I) =
    (Complex.exp ((2-s)*base k) * atom n 2) *
      Complex.exp (↑(-t*loc k n)*Complex.I) := by
  rw [atom,atom,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,loc]
  push_cast
  ring_nf

lemma integrand (k n : ℕ) (s : ℂ) (t : ℝ) :
    line (pairKernel k s) 2 t * (log n * atom n (2 + t*Complex.I)) =
    front k n s * (Complex.exp (↑(-t*loc k n)*Complex.I) * osc (factor k,2-s) t) := by
  rw [line,Complex.ofReal_ofNat,pairKernel,show 2+t*Complex.I-s = 2-s+t*Complex.I by ring,vertical]
  rw [front]
  have h := shift_exp k n s t
  rw [show 2+t*Complex.I-s = 2-s+t*Complex.I by ring] at h
  linear_combination (norm:=ring) ((twoPi:ℂ)⁻¹ * log n * osc (factor k,2-s) t) * h

lemma unshift (k n : ℕ) (s : ℂ) :
    front k n s * ((twoPi:ℂ) * test (factor k,2-s) (loc k n)) =
    weight k n * atom n s := by
  have he : Complex.exp ((2-s)*base k) * atom n 2 *
      Complex.exp ((2-s)*loc k n) = atom n s := by
    rw [atom,atom,← Complex.exp_add,← Complex.exp_add,loc]
    push_cast
    ring_nf
  have ht : (profile (factor k) (loc k n):ℂ) * log n = weight k n := by
    exact_mod_cast sample k n
  have hp : (twoPi:ℂ) ≠ 0 := by exact_mod_cast twoPi_pos.ne'
  rw [← ht,← he]
  simp only [front,test]
  field_simp

theorem formula (k : ℕ) (s : ℂ) (n : ℕ) :
    (∫ t : ℝ, line (pairKernel k s) 2 t * (log n * atom n (2 + t*Complex.I))) =
    weight k n * atom n s := by
  simp_rw [integrand]
  rw [integral_const_mul,inversion,unshift]

end Scalar

end Degree
