import Degree.DialModel
import Degree.TailTurns

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma cis_displacement (t : ℝ) : ‖cis t - 1‖ ≤ 2*|t| := by
  rcases le_total |t| 1 with h|h
  · have he : ‖(t:ℂ)*Complex.I‖ = |t| := by simp
    rw [← he]
    exact Complex.norm_exp_sub_one_le (he.le.trans h)
  · apply (norm_sub_le _ _).trans
    rw [norm_cis,norm_one]
    linarith

lemma turn_displacement (j : Line) (e : ℕ) {x : ℝ} (hx : Real.sin x ≠ 0)
    (r : ℕ) (z : Circle) (t : ℝ) :
    |phase j e x ((Circle.exp t*z)^r) - phase j e x (z^r)| ≤
      2*j.a*|t| * r*|Real.sin x|⁻¹ := by
  unfold phase
  rw [← Complex.sub_re,circle_pow,circle_pow,Circle.coe_mul,
    show (Circle.exp t:ℂ) = cis t from rfl,mul_pow,mul_pow,cis_pow,cis_pow]
  apply (Complex.abs_re_le_norm _).trans
  rw [show offset j e x * (cis ((j.a:ℝ)*(r*t)) * (((z:ℂ)^r)^j.a)) -
      offset j e x * (((z:ℂ)^r)^j.a) = offset j e x * (((z:ℂ)^r)^j.a) *
      (cis ((j.a:ℝ)*(r*t))-1) by ring]
  rw [norm_mul,norm_mul,offset_norm _ _ hx,norm_pow,norm_pow,Circle.norm_coe,
    one_pow,one_pow,mul_one]
  apply (mul_le_mul_of_nonneg_left (cis_displacement _) (by positivity : 0 ≤ |Real.sin x|⁻¹)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg j.a : (0:ℝ) ≤ j.a),abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  exact le_of_eq (by ring)

end Degree
