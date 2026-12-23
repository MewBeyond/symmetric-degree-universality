import Degree.FormProduct

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace CM
open Real

variable {E : Curve} {s : Finset ℕ}

/-- Averaging before charging the angle weight. The half-sized subproblem
uses a quarter of the quadratic budget. -/
theorem Points.weight (C : Points E) (T : ℕ)
    (hs : ∀ p ∈ s, E.Ord p ∧ E.disc p ≤ T^2) :
    (∑ p ∈ s, log (p:ℝ) / √(E.disc p)) ≤ 24*C.cost*T^2*(1 + log T) := by
  induction T using Nat.strong_induction_on generalizing s with
  | h T ih =>
    by_cases hz : T = 0
    · have ht : s = ∅ := eq_empty_of_forall_notMem fun p hp => by
        have hh := (hs p hp).1.1.disc_pos
        simpa [hz,hh.ne'] using (hs p hp).2
      simp [ht,hz]
    let u := T/2
    have hl : u < T := by unfold u;omega
    have hp : (0:ℝ)<T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    let test := fun p => E.disc p ≤ u^2
    rw [← sum_filter_add_sum_filter_not s test]
    have hm (p) (hh : p ∈ s.filter test) : E.Ord p ∧ E.disc p ≤ u^2 :=
      ⟨(hs p (mem_filter.mp hh).1).1,(mem_filter.mp hh).2⟩
    have hu := ih u hl hm
    have hu' : (u:ℝ) ≤ T/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
      exact_mod_cast (show u*2 ≤ T by unfold u;omega)
    have hslog : log (u:ℝ) ≤ log T := by
      rcases eq_or_ne u 0 with hu0|hu0
      · simpa [hu0] using log_natCast_nonneg T
      exact log_le_log (by positivity) (by exact_mod_cast hl.le)
    have hc := C.positive
    have h1 : (∑ p ∈ s.filter test, log (p:ℝ)/√(E.disc p)) ≤
        24*C.cost*((T:ℝ)/2)^2*(1+log T) := by
      have hlog := log_natCast_nonneg u
      refine hu.trans ?_
      gcongr
    have h2 : (∑ p ∈ s with ¬test p, log (p:ℝ)/√(E.disc p)) ≤
        6*C.cost*T^3*(1+log T)/(T/3) := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (C.logs T hs) (by positivity))
      rw [sum_div]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => ¬test p) s)
        (fun p _ _ => div_nonneg (log_natCast_nonneg p) (by positivity)))
      refine sum_le_sum fun p hh => div_le_div_of_nonneg_left (log_natCast_nonneg _) (by positivity) ?_
      have hx : u^2 < E.disc p := Nat.lt_of_not_ge (mem_filter.mp hh).2
      have hj : T^2 ≤ 9*E.disc p := by
        by_cases he : u = 0
        · have ht : T = 1 := by unfold u at he;omega
          rw [ht]; nlinarith
        have k : T ≤ u*3 := by unfold u at *;omega
        nlinarith [Nat.pow_le_pow_left k 2]
      have hw : (T:ℝ)^2 ≤ 9*E.disc p := by exact_mod_cast hj
      nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) (E.disc p)),sqrt_nonneg (E.disc p)]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    field_simp
    ring

end CM

end Degree
