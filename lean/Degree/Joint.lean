import Degree.Compare

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Prescription

variable {E : Curve} {F : Completion} {β ε : ℝ} {e : ℕ}
  {K : Panel} {J : Finset Line} {T : Finset ℝ} {R : ℕ}

/-- Joint approximation in each sufficiently long translated window. -/
theorem joint (g : ClassicalData E F) (h : P3 F) (m : MellinInput) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (Y : Prescription K J T R)
    (he : e < 2) (hε : 0 < ε) :
    Frequent β e (Y.success (center E) 0 ε) := by
  have hv := Y.allowed
  have hw := Arena.attain g h m C r (A:=reflectTimes K T R) ha hv he hε
  apply hw.mono
  filter_upwards [all_large J] with n hn
  intro hn' j
  have hp : 0 < j.val.eval n := lt_trans zero_lt_one (hn j)
  refine ⟨hp,Y.translate j (center_hol (smooth_prime g h m) (Line.index_pos hp)) ?_⟩
  exact (norm_le_pi_norm ((reflectTimes K T R).centered E J n - Y.vector) j).trans_lt hn'

/-- Simultaneous uncentred differences on the canonical branches. -/
theorem ratios (g : ClassicalData E F) (h : P3 F) (m : MellinInput) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (Y : Prescription K J T R)
    (he : e < 2) (hε : 0 < ε) :
    Frequent β e (Y.success (ratio E) 1 ε) := by
  let A := reflectTimes K T R
  have hs : 1/2 < A.K.lo := by change 1/2 < K.lo;linarith [K.low]
  have hv := Arena.inc_admissible Y.allowed (Arena.correction_aim hs E)
  have hw := Arena.attain g h m C r (A:=A) ha hv he (half_pos hε)
  apply hw.mono
  filter_upwards [all_large J] with n hn
  intro hn' j
  have ht := hn j
  have hd : 1 < j.val.index n := by unfold Line.index;omega
  have sm := smooth_prime g h m
  exact ⟨ht,Y.translate j (ratio_hol sm hd) (Arena.ratio_all sm hs hn hn' j)⟩

end Prescription

end Degree
