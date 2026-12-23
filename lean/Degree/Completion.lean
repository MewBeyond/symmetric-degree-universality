import Degree.Dirichlet
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-! Transparent inputs to the smooth formula. At index d the Euler degree
is 2d+1. The logarithmic coefficient u(p^r) is the local power sum divided
by r, so u(n) log n is the coefficient of the negative logarithmic derivative. -/

open Real

structure Completion where
  completed : ℕ → ℂ → ℂ
  zeros : ℕ → ℕ → ℂ
  coef : ℕ → ℕ → ℂ
  logLevel : ℕ → ℝ
  gammaD : ℂ → ℂ

/-- The only conditional input. Each occurrence of d refers to Sym^(2d)
of the same curve in unitary normalization. -/
def P3 (F : Completion) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ z : ℂ, F.completed d z = 0 → z.re = 1/2

/-- One real gamma at the parity offset, with the others paired by
duplication into d complex gamma factors. -/
def shift (d i : ℕ) : ℕ :=
  if i = 0 then d%2 else if i ≤ d then i else i-d+1

def Completion.arch (F : Completion) (d : ℕ) (z : ℂ) : ℂ :=
  F.logLevel d / (2:ℂ) + ∑ i ∈ range (2*d+1), F.gammaD (z + shift d i)

def Completion.ld (F : Completion) (d : ℕ) (z : ℂ) : ℂ :=
  deriv (F.completed d) z / F.completed d z

def Completion.euler (F : Completion) (d : ℕ) (z : ℂ) : ℂ :=
  F.arch d z - F.ld d z

/-- Tame codimension and positive ramification intervals. All lengths
and the number of intervals are fixed independently of d. -/
def Ramification (E : Curve) (F : Completion) : Prop :=
  ∃ (count : ℕ → ℕ) (width : ℕ → ℕ → ℝ) (codim : ℕ → ℕ → ℕ → ℕ),
    (∀ p i, 0 ≤ width p i) ∧ (∀ p i d, codim p i d ≤ 2*d+1) ∧
    ∀ d : ℕ, 0 < d → F.logLevel d =
      ∑ p ∈ E.conductor.primeFactors, log p *
        ∑ i ∈ range (count p), width p i * codim p i d

/-- Archimedean data, Euler identity, self-dual order-one product and
local reciprocal-root bounds. The two last identities concern all zeros
enumerated with multiplicities. They do not presume a critical line. -/
structure ClassicalData (E : Curve) (F : Completion) : Prop where
  ramification : Ramification E F
  digamma : ∃ C > (0:ℝ), ∀ z : ℂ, 1/2 ≤ z.re →
    ‖F.gammaD z‖ ≤ C * log (3+‖z‖)
  gamma_regular : DifferentiableOn ℂ F.gammaD (half 0)
  support : ∀ d : ℕ, 0 < d → ∀ n, ¬ IsPrimePow n → F.coef d n = 0
  unitarity : ∀ d : ℕ, 0 < d → ∀ n, ‖F.coef d n‖ ≤ dim d
  good : ∀ d : ℕ, 0 < d → ∀ p, E.Good p → ∀ r : ℕ, 0 < r →
    F.coef d (p^r) = (charE d (r * E.θ p) : ℂ)/r
  entire : ∀ d : ℕ, 0 < d → Differentiable ℂ (F.completed d)
  right : ∀ d : ℕ, 0 < d → ∀ z ∈ half 1, HasSum (eTerm (F.coef d) z) (F.euler d z)
  roots : ∀ d : ℕ, 0 < d → ∀ j, F.completed d (F.zeros d j) = 0
  real_sum : ∀ d : ℕ, 0 < d →
    HasSum (fun j => ((2 - F.zeros d j)⁻¹).re) (F.ld d 2).re
  differences : ∀ d : ℕ, 0 < d → ∀ z : ℂ, F.completed d z ≠ 0 →
    HasSum (fun j => (z - F.zeros d j)⁻¹ - (2 - F.zeros d j)⁻¹)
      (F.ld d z - F.ld d 2)

end Degree
