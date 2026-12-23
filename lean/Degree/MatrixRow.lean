import Degree.Column
import Degree.Abel
import Degree.Invert

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena
variable {J : Finset Line} {A : Arena} {E : Curve}

def rowObs (L : J → A.Obs) (i : J) : A.Obs :=
  ∑ j ∈ path i, (pathWeight (lag i j):ℂ) • L j

def signal (E : Curve) (L : J → A.Obs) (i : J) (p : ℕ) : ℂ :=
  if E.Ord p then
    ∑ j ∈ path i, (lagCos (lag i j) (E.θ p):ℂ) * L j (A.basisWave p)
  else 0

def errorSum (L : J → A.Obs) (i : J) (H : J → ℂ → ℂ) (z : ℂ) :=
  ∑ j ∈ path i, L j (A.shiftRead (H j) z)

lemma error_hol {H : J → ℂ → ℂ} (i : J) (L : J → A.Obs)
    (h : ∀ j, DifferentiableOn ℂ (H j) (half (3/4))) (z : ℂ) (hz : 0 ≤ z.re) :
    AnalyticAt ℂ (errorSum L i H) z := by
  let U := half (3/4-A.K.lo)
  have hu : z ∈ U := show 3/4 - A.K.lo < z.re by linarith [A.K.low]
  refine analytic_sum (f:=fun j w => L j (A.shiftRead (H j) w)) fun j _ => ?_
  apply ((L j).analyticAt _).comp (f:=A.shiftRead (H j))
  refine A.shift_hol (open_half _) (fun w hw s hs => ?_) z hu
  have hv : A.K.lo ≤ s.re := by
    rcases hs with hs|⟨t,_,rfl⟩
    · exact hs.1.1
    · rw [slot_re]; exact (A.K.width.trans A.K.high).le
  apply (h j).analyticOnNhd (open_half _)
  change 3/4-A.K.lo < w.re at hw
  change 3/4 < (s+w).re
  rw [Complex.add_re]
  linarith

lemma row_sum (L : J → A.Obs) (i : J) {H : J → ℂ → ℂ}
    (hh : ∀ j, DifferentiableOn ℂ (H j) (half (3/4)))
    (hr : ∀ j (w : ℂ), 1 < w.re → HasSum
      (fun p => angular E (lagCos (lag i j)) p * atom p w)
      ((pathWeight (lag i j):ℂ)*zLog w + H j w))
    {z : ℂ} (hz : 1 < z.re) :
    HasSum (eTerm (signal E L i) z)
      (rowObs L i (A.shiftRead zLog z) + errorSum L i H z) := by
  have h := hasSum_sum (s:=path i) (fun j _ =>
    (A.column E (lag i j) hz (hh j) (hr j)).map (L j) (L j).continuous)
  simp only [map_add,map_smul,smul_eq_mul,sum_add_distrib] at h
  rw [rowObs,ContinuousLinearMap.sum_apply,errorSum]
  refine h.congr_fun (fun p => ?_)
  by_cases hp : E.Ord p
  · simp only [eTerm,signal,if_pos hp,Function.comp_apply,map_smul,
      smul_eq_mul,angular,sum_mul]
    exact sum_congr rfl (fun j _ => by ring)
  · simp [eTerm,signal,angular,hp]

end Arena

end Degree
