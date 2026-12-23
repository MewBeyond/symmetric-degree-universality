import Degree.Annulus

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Uniform convergence of the entire distribution, with no atoms or flat
intervals on the support. The error is absolute even at a moving radius. -/
structure FullLaw (β : ℝ) (e : ℕ) (P : ℝ → ℕ → Prop) (F : ℝ → ℝ) : Prop extends Profile F where
  strict : StrictMonoOn F (Set.Ici 0)
  uniform : UniformLaw β e P F

lemma FullLaw.range {β t : ℝ} {e : ℕ} {P : ℝ → ℕ → Prop} {F : ℝ → ℝ}
    (h : FullLaw β e P F) (ht : 0 < t) : 0 < F t ∧ F t < 1/2 := by
  have hl := h.strict (Set.left_mem_Ici (a:=(0:ℝ))) (Set.mem_Ici.mpr ht.le) ht
  have hh := h.strict (Set.mem_Ici.mpr ht.le)
    (Set.mem_Ici.mpr (by linarith : 0 ≤ t + 1)) (by linarith)
  exact ⟨(h.nn _).trans_lt hl,hh.trans_le (h.half _)⟩

namespace Prescription
open Arena

variable {K : Panel} {J : Finset Line} {T : Finset ℝ} {R : ℕ}
  {E : Curve} {e n : ℕ} {β ε : ℝ} (Y : Prescription K J T R)

variable {F : Completion}

/-- The distribution theorem for the centred tuple. -/
theorem centered_law (g : ClassicalData E F) (h : P3 F) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (he : e < 2) :
    FullLaw β e (Y.success (center E) 0) (Y.proportion E e) := by
  have s := smooth_prime g h mellin
  obtain ⟨hh,hw⟩ := Y.center_profile s C r ha he
  refine ⟨hh,Y.strict r hw ?_ (fun W _ hδ => W.joint g h mellin C r ha he hδ),hw⟩
  filter_upwards [all_large J] with n hn
  intro j
  exact ⟨center_hol s (Line.index_pos (lt_trans zero_lt_one (hn j))),center_symm E _⟩

/-- The distribution theorem for simultaneous uncentred log differences. -/
theorem ratios_law (g : ClassicalData E F) (h : P3 F) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (he : e < 2) :
    FullLaw β e (Y.success (ratio E) 1) (Y.ratioProportion E e) := by
  have s := smooth_prime g h mellin
  obtain ⟨hh,hw⟩ := Y.ratio_profile s C r ha he
  refine ⟨hh,Y.strict r hw ?_ (fun W _ hδ => W.ratios g h mellin C r ha he hδ),hw⟩
  filter_upwards [all_large J] with n hn
  intro j
  have ht := hn j
  have hd : 1 < j.val.index n := by unfold Line.index;omega
  exact ⟨ratio_hol s hd,fun z => by simp [ratio,raw_symm]⟩

end Prescription

end Degree
