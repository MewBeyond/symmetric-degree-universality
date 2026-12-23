import Degree.Observer
import Mathlib.Analysis.Calculus.Deriv.ZPow

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Topology

def lead (n : ℕ) : ℂ := (-1:ℂ)^n * n.factorial

lemma lead_ne (n : ℕ) : lead n ≠ 0 := by
  unfold lead
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')

lemma reciprocals (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => z⁻¹) = fun z => lead n * z ^ (-(n:ℤ)-1) := by
  induction n with
  | zero => ext; simp [lead]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    rw [deriv_const_mul_field,deriv_zpow,Nat.cast_succ,neg_add,← sub_eq_add_neg]
    simp only [lead,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one]
    ring

lemma pole_kernel (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ => (w-1)⁻¹) z = lead n / (z-1)^(n+1) := by
  have h := iteratedDeriv_comp_add_const n (fun w : ℂ => w⁻¹) (-1)
  rw [show (fun w : ℂ => (w-1)⁻¹) = fun w => (w + -1)⁻¹ from rfl,h,reciprocals]
  simp only [show -(n:ℤ)-1 = -((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,
    sub_eq_add_neg,div_eq_mul_inv]

def approach (t u : ℝ) : ℂ := u - t * Complex.I

@[simp] lemma approach_re (t u : ℝ) : (approach t u).re = u := by simp [approach]

lemma approach_lim (t : ℝ) : Tendsto (approach t) (𝓝[>] 0) (𝓝 (approach t 0)) :=
  (show Continuous (approach t) by unfold approach; fun_prop).continuousWithinAt

def Quiet (T : ℂ → ℂ) := ∀ t : ℝ,
  Tendsto (fun u : ℝ => (u:ℂ)*T (approach t u)) (𝓝[>] 0) (𝓝 0)

lemma zeta_derivs {z : ℂ} (hz : 1 < z.re) (n : ℕ) :
    iteratedDeriv n zLog z = lead n / (z-1)^(n+1) -
      iteratedDeriv n (logDeriv zetaReg) z := by
  have he : zLog =ᶠ[𝓝 z] (fun w => (w-1)⁻¹) - logDeriv zetaReg := by
    filter_upwards [(open_half 1).mem_nhds (show z ∈ half 1 from hz)] with w hw
    exact pole_identity hw
  have h : AnalyticAt ℂ (fun w => (w-1)⁻¹) z := (analyticAt_id.sub
    analyticAt_const).inv (sub_ne_zero.mpr (show z ≠ 1 by rintro rfl; simp at hz))
  rw [he.iteratedDeriv_eq n,iteratedDeriv_sub h.contDiffAt
    (reg_analytic z hz.le).contDiffAt,pole_kernel]

end Degree
