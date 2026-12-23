import Degree.Pulse

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Boundary

/-- A direction for a real scalar evaluation. The sign of the ordinate has
been chosen so only nonnegative frequencies can occur. -/
structure Direction where
  t : ℝ
  w : ℂ
  nn : 0 ≤ t
  unit : ‖w‖ = 1
  real : t = 0 → conj w = w

def oscillate (t : ℝ) (p : ℕ) := atom p (t * Complex.I)

lemma unit_osc (t : ℝ) (p : ℕ) : ‖oscillate t p‖ = 1 := by
  simp [oscillate,atom_exp_norm]

lemma slot_atom (p : ℕ) (t : ℝ) : atom p (slot t) = atom p 1 * oscillate t p :=
  atom_add _ _ _

lemma unit_add (p : ℕ) (s t : ℝ) : oscillate (s+t) p =
    oscillate s p * oscillate t p := by
  rw [oscillate,Complex.ofReal_add,add_mul,atom_add];rfl

namespace Direction
variable (u : Direction)

def projection (p : ℕ) := |(u.w * oscillate u.t p).re|

lemma proj_le (p : ℕ) : u.projection p ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,u.unit,unit_osc,mul_one]

def wave (p : ℕ) := conj u.w + u.w * oscillate (2*u.t) p

lemma wave_id (p : ℕ) :
    u.wave p = (2*((u.w*oscillate u.t p).re:ℂ)) * oscillate u.t p := by
  have hu : conj (oscillate u.t p) * oscillate u.t p = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_osc]
    norm_num
  rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.add_conj,wave,two_mul u.t,unit_add,map_mul,add_mul,
    mul_assoc (conj _),hu,mul_one,mul_assoc,add_comm]

lemma wave_size (p : ℕ) : ‖u.wave p‖ = 2*u.projection p := by
  rw [wave_id,norm_mul,unit_osc,mul_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs]
  rfl

def leading := conj u.w + u.w * if u.t = 0 then 1 else 0

lemma leading_ne : u.leading ≠ 0 := by
  have hn : u.w ≠ 0 := norm_ne_zero_iff.mp (by rw [u.unit];norm_num)
  unfold leading
  by_cases h : u.t = 0
  · rw [if_pos h,u.real h,mul_one,← two_mul]
    exact mul_ne_zero (by norm_num) hn
  rw [if_neg h,mul_zero,add_zero]
  simpa using hn

end Direction
end Boundary

end Degree
