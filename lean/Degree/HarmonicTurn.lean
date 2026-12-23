import Degree.SmallTurn

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena
open Random

variable {A : Arena} {E : Curve} {J : Finset Line} {α : ℝ} {p : ℕ}

def expense (Γ : A.Rims α) (J : Finset Line) :=
  Real.sqrt Γ.cost * (2*((J.sup Line.a:ℕ):ℝ))

lemma expense_nn (Γ : A.Rims α) (J : Finset Line) : 0 ≤ expense Γ J := by
  unfold expense
  positivity

lemma turn_expense (Γ : A.Rims α) (hs : 5/6 < Γ.σ)
    (j : J) (e : ℕ) (z : Dials) (ho : E.Ord p) (t : ℝ) (n : ℕ) :
    ‖A.harmonic E j.val e (p,n) (adjust p t * z) - A.harmonic E j.val e (p,n) z‖ ≤
    (expense Γ J * |t|) * strongCost Γ.σ (p,n) := by
  simp only [harmonic,if_pos ho,Pi.mul_apply,adjust,if_true,← sub_smul]
  rw [← Complex.coe_smul,← read_mul (A.all_seen (cell_entire _)),expense,
    mul_assoc (Real.sqrt Γ.cost) _ |t|,mul_assoc (Real.sqrt Γ.cost)]
  apply Γ.single (mul_nonneg (by positivity) (strong_nn _ _))
      ((cell_entire _).const_mul _).differentiableOn
  intro s hr _
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,logCell,norm_div,norm_pow,Complex.norm_natCast]
  have h := (ho.harmonic (r:=n+2) (by omega)).1
  have hb := turn_displacement j.val e h (n+2) (z p) t
  have hi : (j.val.a:ℝ) ≤ (J.sup Line.a:ℕ) := by exact_mod_cast le_sup (f:=Line.a) j.property
  apply (mul_le_mul_of_nonneg_right hb (by positivity :
    0 ≤ ‖atom p s‖ ^ (n+2) / ((n+2:ℕ):ℝ))).trans
  calc
    _ = (2*j.val.a*|t|) * (|Real.sin (((n+2:ℕ):ℝ)*E.θ p)|⁻¹ * ‖atom p s‖ ^ (n+2)) := by
      have hn : ((n+2:ℕ):ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ _ := by
      exact mul_le_mul (by gcongr) (atom_strong ho hs hr n) (by positivity) (by positivity)

end Arena

end Degree
