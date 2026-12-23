import Degree.Batch
import Degree.Variance
import Degree.TileCost

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
namespace Arena.Rims

variable {E : Curve} {A : Arena} {J : Finset Line} {α : ℝ} (Γ : A.Rims α)

/-- The same bound works for rounding a convex mean and for random grid rotations. -/
theorem packet_cost {P : Finset ℕ} {D : ℕ}
    (hp : ∀ p ∈ P, E.Ord p) (μ : P → Law D) (f : P → Fin D → J → ℝ)
    (hf : ∀ p j, (μ p).avg (fun i => f p i j) = 0)
    (hc : ∀ p i j, |f p i j| ≤ 2 * |sin (E.θ p)|⁻¹) :
    ∑ x : P → Fin D, Law.weight μ x *
        ‖∑ p : P, (fun j => f p (x p) j • A.basisWave p.val : A.Vectors J)‖^2 ≤
      Γ.fee J * ∑ p ∈ P, (2 * bodyCost E Γ.σ p)^2 := by
  refine Γ.batch (fun i _ => Law.weight_nn μ i) (sum_nonneg (fun _ _ => sq_nonneg _)) ?_
  intro j
  let g (x : P → Fin D) (z : ℂ) := ∑ p : P, (f p (x p) j:ℂ) * atom p.val z
  have hd (x : P → Fin D) : DifferentiableOn ℂ (g x) (half α) :=
    (Differentiable.fun_sum fun p _ => (atom_entire p.val).const_mul _).differentiableOn
  have he (x : P → Fin D) :
      (∑ p : P, (fun j => f p (x p) j • A.basisWave p.val : A.Vectors J)) j = A.read (g x) := by
    rw [sum_apply]
    exact (basis_read (A:=A) Subtype.val (fun p => f p (x p) j)).symm
  simp_rw [he]
  apply Γ.energy (fun i _ => Law.weight_nn μ i) (sum_nonneg (fun _ _ => sq_nonneg _))
    (fun x _ => hd x)
  intro z hz _
  rw [← sum_coe_sort P]
  refine Law.variance (B:=fun p : P => 2 * bodyCost E Γ.σ p.val) (f:=fun p i => f p i j) (fun p => hf p j)
    (fun p => atom p.val z) (fun p i => ?_)
  have ho := hp _ p.property
  dsimp only
  rw [bodyCost,if_pos ho,← mul_assoc]
  exact mul_le_mul (hc _ _ _) (atom_at ho.1.1.pos hz) (norm_nonneg _) (by positivity)

end Arena.Rims

end Degree
