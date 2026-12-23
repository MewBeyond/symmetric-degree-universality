import Degree.HarmonicTurn

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena
open Random

variable {A : Arena} {E : Curve} {J : Finset Line} {α : ℝ} {p e : ℕ}

lemma separated (z : Dials) (t : ℝ) {q : ℕ} (h : q ≠ p) (n : ℕ) :
    A.chord E J e (adjust p t * z) (q,n) - A.chord E J e z (q,n) = 0 := by
  funext j
  simp [chord,harmonic,adjust,h]

def penalty (Γ : A.Rims α) (J : Finset Line) (p : ℕ) :=
  expense Γ J * ∑' n, strongCost Γ.σ (p,n)

lemma penalty_nn (Γ : A.Rims α) (J : Finset Line) (p : ℕ) : 0 ≤ penalty Γ J p :=
  mul_nonneg (expense_nn _ _) (tsum_nonneg (fun _ => strong_nn _ _))

lemma penalty_sum (Γ : A.Rims α) (hs : 5/6 < Γ.σ) (J : Finset Line) :
    Summable (penalty Γ J) :=
  (strong_sum hs).prod.mul_left _

theorem higher_change (Γ : A.Rims α) (hs : 5/6 < Γ.σ) (J : Finset Line) (e : ℕ)
    (z : Dials) (ho : E.Ord p) (t : ℝ) :
    ‖(∑' u, A.chord E J e (adjust p t * z) u) - ∑' u, A.chord E J e z u‖ ≤
      |t| * penalty Γ J p := by
  have h := chord_sum Γ hs E J e (adjust p t * z)
  have h' := chord_sum Γ hs E J e z
  rw [← h.tsum_sub h',(h.sub h').tsum_prod,tsum_eq_single p]
  · let C := expense Γ J * |t|
    have hh := ((strong_sum hs).prod_factor p).mul_left C
    have hb (n : ℕ) :
        ‖A.chord E J e (adjust p t * z) (p,n) - A.chord E J e z (p,n)‖ ≤
         C * strongCost Γ.σ (p,n) := by
      refine (pi_norm_le_iff_of_nonneg
        (mul_nonneg (mul_nonneg (expense_nn _ _) (abs_nonneg _)) (strong_nn _ _))).2 ?_
      intro j
      exact turn_expense Γ hs j e z ho t n
    have hn := hh.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    apply (norm_tsum_le_tsum_norm hn).trans
    exact (hn.tsum_le_tsum hb hh).trans (le_of_eq (by
      rw [tsum_mul_left,penalty]
      unfold C
      ring))
  · intro q hn
    simp only [separated z t hn,tsum_zero]

end Arena

end Degree
