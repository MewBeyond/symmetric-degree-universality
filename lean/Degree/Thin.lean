import Degree.DiscWeight

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace CM

open Real
variable {E : Curve} {s : Finset ℕ} {Y P : ℝ}

lemma Points.real_cost (C : Points E) (hy : 1 ≤ Y)
    (hs : ∀ p ∈ s, E.Ord p ∧ (E.disc p:ℝ) ≤ Y) :
    ((∑ p ∈ s, log (p:ℝ)) ≤ 48*C.cost * (√Y)^3 * (1+log (2*Y))) ∧
    ((∑ p ∈ s, log (p:ℝ)/√(E.disc p)) ≤ 96*C.cost*Y*(1+log (2*Y))) := by
  let T := ⌈√Y⌉₊
  have ht : √Y ≤ (T:ℝ) := Nat.le_ceil _
  have hu : (T:ℝ) ≤ 2*√Y := by
    have hl := (one_le_sqrt.mpr hy)
    have hh : (T:ℝ) < √Y+1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
    linarith
  have hp : (0:ℝ) < T := by linarith [one_le_sqrt.mpr hy]
  have hd : ∀ p ∈ s, E.Ord p ∧ E.disc p ≤ T^2 := by
    intro p h
    refine ⟨(hs p h).1,?_⟩
    exact_mod_cast (hs p h).2.trans (sqrt_le_iff.mp ht).2
  have hc := C.positive
  have hl := log_natCast_nonneg T
  have hlog : log T ≤ log (2*Y) := log_le_log hp
    (hu.trans (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩) (by norm_num)))
  constructor
  · refine (C.logs T hd).trans (le_trans (b:=6*C.cost*(2*√Y)^3*(1+log (2*Y))) ?_ ?_)
    · gcongr
    · exact le_of_eq (by ring)
  · refine (C.weight T hd).trans (le_trans (b:=24*C.cost*(2*√Y)^2*(1+log (2*Y))) ?_ ?_)
    · gcongr
    · rw [mul_pow,sq_sqrt (by linarith : 0 ≤ Y)]
      exact le_of_eq (by ring)

theorem Points.thin (C : Points E) (hy : 1 ≤ Y) (hp : 1 < P)
    (hs : ∀ p ∈ s, E.Ord p ∧ P ≤ p ∧ (E.disc p:ℝ) ≤ Y) :
    (#s:ℝ) ≤ 48*C.cost * (√Y)^3 * (1+log (2*Y))/log P := by
  rw [le_div_iff₀ (log_pos hp), ← nsmul_eq_mul,← sum_const]
  exact le_trans (sum_le_sum fun p hh => log_le_log (by linarith) (hs p hh).2.1)
    (C.real_cost hy (fun p h => ⟨(hs p h).1,(hs p h).2.2⟩)).1

lemma CurveCharge {p : ℕ} (ho : E.Good p) :
    |sin (E.θ p)|⁻¹ = (2*√p)/√(E.disc p) := by
  rw [ho.disc_re,show 4*(p:ℝ)*sin (E.θ p)^2 = (2*√p*sin (E.θ p))^2 by
    rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _)];ring]
  have hp := ho.pp
  have ha := ho.sine
  rw [sqrt_sq (by positivity),abs_of_pos ha]
  field_simp

end CM

end Degree
