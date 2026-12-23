import Degree.Equivalence
import Degree.Decay

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Prescription
open Arena Random

variable {K : Panel} {J : Finset Line} {T : Finset ℝ} {R : ℕ}
  {E : Curve} {e n : ℕ} {β ε : ℝ} (Y : Prescription K J T R)

/-- Full-window proportions, including the parity factor. -/
def proportion (E : Curve) (e : ℕ) (ε : ℝ) :=
  chance (fun j : J => (reflectTimes K T R).coordinate E e j) Y.vector ε / 2

def ratioProportion (E : Curve) (e : ℕ) (ε : ℝ) :=
  chance (fun j : J => (reflectTimes K T R).consecutive E e j) (Y.shifted E) ε / 2

theorem center_limit (s : SmoothPrime E) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (he : e < 2) (hε : 0 < ε) :
    WindowLimit β e (Y.success (center E) 0 ε) (Y.proportion E e ε) := by
  have hh := chance_runs (fun j : J => (reflectTimes K T R).coordinate E e j) s C r ha
    Y.nonempty (fun j => (Y.allowed j).2) ε
  apply (exact_windows r he ⟨MeasureTheory.measureReal_nonneg,
    MeasureTheory.measureReal_le_one⟩ hh).transport
  exact (all_large J).mono fun _ hn => Y.center_iff s hε e hn

theorem ratio_limit (s : SmoothPrime E) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (he : e < 2) (hε : 0 < ε) :
    WindowLimit β e (Y.success (ratio E) 1 ε) (Y.ratioProportion E e ε) := by
  have hh := chance_runs (fun j : J => (reflectTimes K T R).consecutive E e j) s C r ha
    Y.nonempty (fun j => (Y.shifted_aim E j).2) ε
  apply (exact_windows r he ⟨MeasureTheory.measureReal_nonneg,
    MeasureTheory.measureReal_le_one⟩ hh).transport
  exact (all_large J).mono fun _ hn => Y.ratio_iff s hε e hn

variable {F : Completion}

theorem joint_exact (g : ClassicalData E F) (h : P3 F) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (he : e < 2) (hε : 0 < ε) :
    0 < Y.proportion E e ε ∧
    WindowLimit β e (Y.success (center E) 0 ε) (Y.proportion E e ε) := by
  have hx := Y.center_limit (smooth_prime g h mellin) C r ha he hε
  exact ⟨hx.positive r (Y.joint g h mellin C r ha he hε),hx⟩

theorem ratio_exact (g : ClassicalData E F) (h : P3 F) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (he : e < 2) (hε : 0 < ε) :
    0 < Y.ratioProportion E e ε ∧
    WindowLimit β e (Y.success (ratio E) 1 ε) (Y.ratioProportion E e ε) := by
  have hx := Y.ratio_limit (smooth_prime g h mellin) C r ha he hε
  exact ⟨hx.positive r (Y.ratios g h mellin C r ha he hε),hx⟩

end Prescription

end Degree
