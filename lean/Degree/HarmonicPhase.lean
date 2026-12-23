import Degree.UpperCells
import Degree.Cylinder
import Degree.Run

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma turn_harmonic (k : ℕ) (x : ℝ) :
    turn (k*x) = turn x ^ k := by
  induction k with
  | zero => simp [turn]
  | succ k ih =>
    rw [pow_succ,← ih]
    unfold turn
    rw [← Circle.exp_add,Nat.cast_succ]
    ring_nf

namespace Arena

variable {E : Curve} {A : Arena} {J : Finset Line} {e l a : ℕ}

/-- Harmonics use powers of the same dial as the linear term. -/
def harmonic (A : Arena) (E : Curve) (j : Line) (e : ℕ) (u : Pair) (z : Dials) :
    A.Space :=
  if E.Ord u.1 then phase j e (((u.2+2:ℕ):ℝ) * E.θ u.1) (z u.1 ^ (u.2+2)) •
    A.read (logCell u) else 0

lemma harmonic_dep (A : Arena) (E : Curve) (j : Line) (e : ℕ) (u : Pair)
    (ha : u.1 < a) : Depends (band E 0 a) (A.harmonic E j e u) := by
  by_cases ho : E.Ord u.1
  · refine ⟨?_,fun x y he => ?_⟩
    · unfold harmonic
      simp only [if_pos ho]
      exact ((phase_cont j e _).comp ((continuous_apply u.1 (A:=fun _ : ℕ => Circle)).pow (u.2+2))).smul (continuous_const (y:=A.read (logCell u)))
    · rw [harmonic,harmonic,he _ (band_mem.mpr ⟨⟨Nat.zero_le _,ha⟩,ho⟩)]
  · simp only [show A.harmonic E j e u = fun _ => 0 by funext z;simp [harmonic,ho]]
    exact ⟨continuous_const,fun _ _ _ => rfl⟩

lemma harmonic_eq {j : Line} (hh : 0 ≤ j.eval (2*l+e)) (u : Pair) :
    A.harmonic E j e u (spin E ^ l) =
    A.read (ordCell E (j.index (2*l+e)) u) := by
  by_cases ho : E.Ord u.1
  · have hp : (spin E ^ l) u.1 ^ (u.2+2) = turn (((u.2+2:ℕ):ℝ) * E.θ u.1)^l := by
      rw [turn_harmonic,Pi.pow_apply,← pow_mul,← pow_mul,Nat.mul_comm]
      rfl
    have hc (d : ℕ) : ordCell E d u =
        fun s => (tailChar E d u:ℂ)*logCell u s := by funext s; simp [ordCell,ho]
    rw [harmonic,if_pos ho,hp,turn_char (ho.harmonic (by omega)).1 hh,
      hc,read_mul (A.all_seen (cell_entire u)),Complex.coe_smul]
    rfl
  · rw [harmonic,if_neg ho,show ordCell E _ u = fun _ => 0 by funext s;simp [ordCell,ho],
      read_zero]

end Arena

end Degree
