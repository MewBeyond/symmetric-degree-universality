import Degree.TestSlope

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

/-- A real linear reading with a single nonvanishing frequency at each
ordinary prime. This covers coordinate readings and consecutive differences. -/
structure Channel (A : Arena) (E : Curve) (J : Finset Line) (e : ℕ) where
  L : A.Vectors J →L[ℝ] A.Space
  a : ℕ
  pos : 0 < a
  coef : ℕ → ℂ
  substantial : ∀ p, E.Ord p → 1 ≤ ‖coef p‖
  tone : ∀ p, E.Ord p → ∀ z : Circle, L (A.beam E J e p z) =
    (coef p * (z:ℂ)^a).re • A.basisWave p
  symmetry : ∀ x, (∀ j, A.reflect (x j) = x j) → A.reflect (L x) = L x

namespace Channel

open Random Boundary
variable {A : Arena} {E : Curve} {J : Finset Line} {e p : ℕ} {z : Dials}
  (B : A.Channel E J e)

def factor (p : ℕ) (z : Dials) := B.coef p * (z p:ℂ)^B.a

lemma substantial_factor (ho : E.Ord p) (z : Dials) :
    1 ≤ |(B.factor p z).re| + |(B.factor p z).im| := by
  apply le_trans _ (Complex.norm_le_abs_re_add_abs_im _)
  rw [factor,norm_mul,norm_pow,Circle.norm_coe,one_pow,mul_one]
  exact B.substantial _ ho

lemma flick_eq (g : A.Space →L[ℝ] ℝ) (ho : E.Ord p) (z : Dials) (t : ℝ) :
    g (B.L (A.beam E J e p (Circle.exp t * z p))) =
    flick (B.factor p z) B.a (g (A.basisWave p)) t := by
  rw [B.tone _ ho,map_smul,smul_eq_mul,Circle.coe_mul,mul_pow,
    show (Circle.exp t:ℂ) = cis t from rfl,cis_pow,flick,factor]
  ring_nf

def quarter := Circle.exp (Real.pi/2/B.a)

lemma quarter_shift {a : ℕ} (ha : a ≤ p) (z : Dials) :
    (B.factor p (beyond B.quarter a * z)).im = (B.factor p z).re := by
  have h : (B.quarter:ℂ)^B.a = Complex.I := by
    have hv : (B.a:ℝ) ≠ 0 := by exact_mod_cast B.pos.ne'
    rw [show (B.quarter:ℂ) = cis (Real.pi/2/B.a) from rfl,cis_pow,
      mul_div_cancel₀ _ hv,cis]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [factor,Pi.mul_apply,beyond,if_pos ha,Circle.coe_mul,mul_pow,h,factor]
  rw [mul_left_comm,mul_comm Complex.I]
  simp

end Channel
end Arena

end Degree
