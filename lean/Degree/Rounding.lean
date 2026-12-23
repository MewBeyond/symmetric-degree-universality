import Degree.Budget

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
namespace Arena

variable {E : Curve} {A : Arena} {J : Finset Line} {α δ : ℝ} {Γ : A.Rims α}
  {a b : ℕ}

def chosen (A : Arena) (E : Curve) (J : Finset Line) (e a b : ℕ) (z : ℕ → Circle) :=
  ∑ p ∈ band E a b, A.beam E J e p (z p)

lemma grid_diff {p : ℕ} (μ : Law (gridSize J)) (e : ℕ) (i : Fin (gridSize J)) :
    A.grid E J e p i - μ.avg (A.grid E J e p) =
      (fun j : J => (phase j.val e (E.θ p) (mesh (gridSize J) i.val) -
        μ.avg (fun u => phase j.val e (E.θ p) (mesh (gridSize J) u.val))) •
        A.basisWave p) := by
  funext j
  simp only [grid,beam,Law.avg,Pi.sub_apply,sum_apply,Pi.smul_apply,sub_smul,sum_smul,
    smul_smul,smul_eq_mul]

theorem rounding (hd : 0 < δ) (h : Γ.small E J (δ^2) a) (e b : ℕ)
    (μ : ℕ → Law (gridSize J)) :
    ∃ z : ℕ → Circle, ‖A.chosen E J e a b z -
      ∑ p ∈ band E a b, (μ p).avg (A.grid E J e p)‖ < δ := by
  let P := band E a b
  have hp : ∀ p ∈ P, E.Ord p := fun _ h => (band_mem.mp h).2
  let u (p : P) (j : J) (i : Fin (gridSize J)) :=
    phase j.val e (E.θ p) (mesh (gridSize J) i.val)
  let f (p : P) (i : Fin (gridSize J)) (j : J) := u p j i - (μ p).avg (u p j)
  have hf (p : P) (i : Fin (gridSize J)) (j : J) :
      |f p i j| ≤ 2 * |sin (E.θ p)|⁻¹ := by
    have hu : ∀ k, |u p j k| ≤ |sin (E.θ p)|⁻¹ :=
      fun _ => phase_bound _ _ (hp _ p.property).1.sine.ne' _
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hu i) ((μ p).bound hu))
  have he := Γ.packet_cost hp (fun p => μ p) f (fun p j => (μ p).center (u p j)) hf
  obtain ⟨x,hx⟩ := Law.choose_lt _ (he.trans_lt (h P fun _ hh => (band_mem.mp hh).1.1))
  let z := patch P (fun p => mesh (gridSize J) (x p).val) (fun _ => 1)
  refine ⟨z,lt_of_pow_lt_pow_left₀ 2 hd.le ?_⟩
  rw [chosen,← sum_sub_distrib,← sum_coe_sort P]
  simp_rw [z,patch_on]
  change ‖∑ p : P, (A.grid E J e p (x p) - (μ p).avg (A.grid E J e p))‖^2 < δ^2
  simp_rw [grid_diff]
  exact hx

end Arena

namespace Arena

theorem rounded_band {A : Arena} {E : Curve} {F : Completion}
    {J : Finset Line} {v : A.Vectors J} {α δ : ℝ} {Γ : A.Rims α} {a : ℕ}
    (g : ClassicalData E F) (h : P3 F) (t : ThinSS E) (hv : A.admissible v)
    (hd : 0 < δ) (hs : Γ.small E J (δ^2) a) (e : ℕ) :
    ∃ b, a < b ∧ ∃ z : ℕ → Circle, ‖A.chosen E J e a b z - v‖ < 2 * δ := by
  obtain ⟨b,hb,μ,hμ⟩ := prescribed_band g h t hv e a hd
  obtain ⟨z,hz⟩ := rounding hd hs e b μ
  refine ⟨b,hb,z,?_⟩
  rw [two_mul]
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _) (add_lt_add hz hμ)

end Arena

end Degree
