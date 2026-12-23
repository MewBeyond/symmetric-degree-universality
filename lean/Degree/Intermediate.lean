import Degree.Rounding
import Degree.Partition

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def scatter (P : Finset ℕ) {D : ℕ} (x : P → Fin D) : ℕ → Circle :=
  patch P (fun p => mesh D (x p).val) 1

def uniformMesh (P : Finset ℕ) (J : Finset Line) (_ : P) := Law.fair (grid_pos J)

lemma centered_mesh {J : Finset Line} (j : J) (w : ℝ) (e : ℕ) (x : ℝ) (z : Circle) :
    (Law.fair (grid_pos J)).avg (fun i => w *
      phase j.val e x (mesh (gridSize J) i.val * z)) = 0 := by
  apply Law.fair_zero
  rw [← mul_sum,← Finset.sum_range (fun k => phase j.val e x (mesh (gridSize J) k * z)),
    phase_zero j, mul_zero]

namespace Arena

variable {E : Curve} {A : Arena} {J : Finset Line} {α δ : ℝ} {Γ : A.Rims α}
  {a b : ℕ}

def middle (A : Arena) (E : Curve) (J : Finset Line) (e k a b : ℕ) (z : ℕ → Circle) :=
  ∑ p ∈ band E a b, cutoff k p • A.beam E J e p (z p)

/-- The estimate is uniform in the base point of the rotation. -/
theorem middle_cost (h : Γ.small E J δ a) (e k b : ℕ) (z : ℕ → Circle) :
    ∑ x, Law.weight (uniformMesh (band E a b) J) x *
      ‖A.middle E J e k a b (scatter (band E a b) x * z)‖^2 < δ := by
  let P := band E a b
  let f (p : P) (i : Fin (gridSize J)) (j : J) := cutoff k p *
    phase j.val e (E.θ p) (mesh (gridSize J) i.val * z p)
  have hp : ∀ p ∈ P, E.Ord p := fun _ h => (band_mem.mp h).2
  have hc (p : P) (i : Fin (gridSize J)) (j : J) :
      |f p i j| ≤ 2 * |sin (E.θ p)|⁻¹ := by
    rw [show f p i j = _ from rfl,abs_mul,abs_of_nonneg (cutoff_nonneg _ _)]
    exact mul_le_mul ((cutoff_le _ _).trans one_le_two)
      (phase_bound _ _ (hp _ p.property).1.sine.ne' _) (abs_nonneg _) zero_le_two
  have he := Γ.packet_cost hp (uniformMesh P J) f
    (fun p j => centered_mesh j _ _ _ _) hc
  refine lt_of_eq_of_lt ?_ (he.trans_lt (h P fun _ hh => (band_mem.mp hh).1.1))
  refine sum_congr rfl fun x _ => ?_
  have hw : A.middle E J e k a b (scatter P x * z) =
      ∑ p : P, (fun j => f p (x p) j • A.basisWave p.val : A.Vectors J) := by
    rw [middle,← sum_coe_sort P]
    refine sum_congr rfl fun p _ => ?_
    funext j
    simp only [beam,Pi.mul_apply,scatter,patch_on,Pi.smul_apply,smul_smul,f]
  rw [hw]

end Arena

end Degree
