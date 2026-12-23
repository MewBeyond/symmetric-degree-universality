import Degree.Energy
import Degree.Density

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {A : Arena} {J : Finset Line} {α : ℝ} {ι : Type}

lemma all_parts (x : A.Vectors J) : ‖x‖^2 ≤ ∑ j, ‖x j‖^2 := by
  have hn := sum_nonneg (s:=univ) (fun (i : J) _ => sq_nonneg ‖x i‖)
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Real.sq_sqrt hn).le
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    Real.le_sqrt_of_sq_le (single_le_sum (fun j _ => sq_nonneg ‖x j‖) (mem_univ i))

variable (Γ : A.Rims α)

def Rims.fee (J : Finset Line) := (J.card+1) * Γ.cost

lemma Rims.fee_pos : 0 < Γ.fee J := by
  unfold fee
  have := Γ.cost_pos
  positivity

theorem Rims.batch {t : Finset ι} {w : ι → ℝ} {x : ι → A.Vectors J} {B : ℝ}
    (hn : ∀ i ∈ t, 0 ≤ w i) (hB : 0 ≤ B)
    (hb : ∀ j : J, ∑ i ∈ t, w i * ‖x i j‖^2 ≤ Γ.cost * B) :
    ∑ i ∈ t, w i * ‖x i‖^2 ≤ Γ.fee J * B := by
  apply le_trans (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (all_parts (x i)) (hn i hi)))
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => hb j)).trans ?_
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,fee,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg Γ.cost_pos.le hB)

lemma basis_read {P : Type} [Fintype P] (k : P → ℕ) (h : P → ℝ) :
    A.read (fun z => ∑ p, (h p:ℂ) * atom (k p) z) =
    ∑ p, h p • A.basisWave (k p) := by
  have hv (p : P) := A.all_seen (atom_entire (k p))
  rw [read_sum (F:=fun p z => (h p:ℂ) * atom (k p) z) (fun p _ => (hv p).mul _)]
  exact sum_congr rfl fun p _ => by rw [read_mul (hv p),Complex.coe_smul];rfl

end Arena

end Degree
