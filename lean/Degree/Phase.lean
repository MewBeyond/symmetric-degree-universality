import Degree.Cross
import Degree.Symmetrize

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

/-- A single phase z drives all slopes at this prime. -/
def offset (j : Line) (e : ℕ) (x : ℝ) :=
  carrier x * cis (2*(j.eval e:ℝ)*x)

def phase (j : Line) (e : ℕ) (x : ℝ) (z : Circle) :=
  (offset j e x * (z:ℂ)^j.a).re

lemma phase_cont (j : Line) (e : ℕ) (x : ℝ) : Continuous (phase j e x) := by
  unfold phase
  exact Complex.continuous_re.comp (continuous_const.mul (continuous_subtype_val.pow _))

lemma offset_norm (j : Line) (e : ℕ) {x : ℝ} (h : sin x ≠ 0) :
    ‖offset j e x‖ = |sin x|⁻¹ := by
  rw [offset,norm_mul,norm_cis,mul_one,norm_carrier h]

lemma phase_bound (j : Line) (e : ℕ) {x : ℝ} (h : sin x ≠ 0) (z : Circle) :
    |phase j e x z| ≤ |sin x|⁻¹ := by
  unfold phase
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_pow,Circle.norm_coe,one_pow,mul_one,offset_norm _ _ h]

variable {J : Finset Line}

lemma offset_lag (e : ℕ) (x : ℝ) {i j : J} (h : j ∈ path i) :
    offset j.val e x = offset i.val e x * cis (2*lag i j*x) := by
  have he : j.val.eval e = i.val.eval e + lag i j := by
    unfold Line.eval lag
    rw [(mem_path _ _).mp h]
    ring
  unfold offset
  rw [he,Int.cast_add,mul_assoc (carrier x),← cis_add]
  congr 2
  ring

lemma phase_zero (i : J) (e : ℕ) (x : ℝ) (z : Circle) :
    (∑ k ∈ range (gridSize J), phase i.val e x (mesh (gridSize J) k * z)) = 0 := by
  have he (w : Circle) : phase i.val e x (w*z) =
      (offset i.val e x * (z:ℂ)^i.val.a * (w:ℂ)^i.val.a).re := by
    rw [phase,Circle.coe_mul,mul_pow,mul_assoc,mul_comm ((z:ℂ)^i.val.a)]
  simp_rw [he]
  exact mesh_re i.val.pos (grid_lt i) _

def turn (x : ℝ) : Circle := Circle.exp (4*x)

lemma turn_char {j : Line} {e l : ℕ} {x : ℝ} (hx : sin x ≠ 0) (h : 0 ≤ j.eval (2*l+e)) :
    phase j e x (turn x ^ l) = charE (j.index (2*l+e)) x := by
  rw [← tone_char hx,phase,circle_pow,show (turn x:ℂ) = cis (4*x) from rfl,
    cis_pow,cis_pow,offset,mul_assoc,← cis_add]
  unfold Line.index
  rw [show ((j.eval (2*l+e)).toNat:ℝ) = (j.eval (2*l+e):ℝ) from by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h]]
  unfold Line.eval
  push_cast
  congr 3
  ring

end Degree
