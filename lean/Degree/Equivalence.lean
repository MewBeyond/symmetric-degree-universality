import Degree.Windows
import Degree.Joint

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Prescription
open Arena

variable {K : Panel} {J : Finset Line} {T : Finset ℝ} {R : ℕ}
  {E : Curve} {e n : ℕ} {β ε : ℝ} (Y : Prescription K J T R)

lemma matches_iff (j : J) (hε : 0 < ε) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (half (1/2))) (hr : RealGerm f) :
    ‖(reflectTimes K T R).read f - Y.vector j‖ < ε ↔ Y.matchesAt j f ε := by
  refine ⟨Y.translate j hf,fun hv => ?_⟩
  have h0 : 1/2 < K.lo := by linarith [K.low]
  have hc : ContinuousOn f K.body := (seen (A:=reflectTimes K T R) h0 hf).1.continuousOn
  rw [Prod.norm_def,max_lt_iff]
  constructor
  · change ‖K.view f - K.view (Y.g j)‖ < ε
    rw [ContinuousMap.norm_eq_iSup_norm]
    simp_rw [ContinuousMap.sub_apply,Panel.view_at hc,Panel.view_at (Y.hol j).continuousOn]
    exact hv.1
  · apply (pi_norm_lt_iff hε).mpr
    rintro ⟨⟨t,ht⟩,⟨r,h⟩⟩
    have hl : r ≤ R := Nat.le_of_lt_succ h
    change ‖iteratedDeriv r f (slot t) - Y.extendedSlot j t r‖ < ε
    have he := Y.slot_conjugate j ht hl
    rcases mem_union.mp ht with ht|ht
    · rw [extendedSlot,if_pos (Y.nn t ht)]
      exact hv.2 _ ht _ hl
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      rw [← he,neg_neg,extendedSlot,if_pos (Y.nn u hu),
        show slot (-u) = conj (slot u) by simp [slot],
        hr.iterated,← map_sub,Complex.norm_conj]
      exact hv.2 _ hu _ hl

lemma center_iff (s : SmoothPrime E) (hε : 0 < ε) (e : ℕ)
    (hn : ∀ j : J, 1 < j.val.eval n) :
    deviation (fun j : J => (reflectTimes K T R).coordinate E e j) Y.vector
      ((reflectTimes K T R).centered E J n) < ε ↔ Y.success (center E) 0 ε n := by
  rw [success,deviation,pi_norm_lt_iff hε]
  refine forall_congr' (fun j => ?_)
  have ht : 0 < j.val.eval n := lt_trans zero_lt_one (hn j)
  rw [and_iff_right ht]
  exact Y.matches_iff j hε (center_hol s (Line.index_pos ht)) (center_symm E _)

end Prescription

namespace Prescription
open Arena

variable {K : Panel} {J : Finset Line} {T : Finset ℝ} {R : ℕ}
  {E : Curve} {e n : ℕ} {β ε : ℝ} (Y : Prescription K J T R)

def shifted (E : Curve) : (reflectTimes K T R).Vectors J :=
  fun j => Y.vector j - (reflectTimes K T R).correction E

lemma shifted_aim (E : Curve) : (reflectTimes K T R).admissible (Y.shifted E) := by
  have ha : 1/2 < K.lo := by linarith [K.low]
  intro j
  exact (Y.allowed j).sub (correction_aim ha E)

lemma ratio_iff (s : SmoothPrime E) (hε : 0 < ε) (e : ℕ)
    (hn : ∀ j : J, 1 < j.val.eval n) :
    deviation (fun j : J => (reflectTimes K T R).consecutive E e j) (Y.shifted E)
      ((reflectTimes K T R).centered E (extended J) n) < ε ↔
      Y.success (ratio E) 1 ε n := by
  rw [success,deviation,pi_norm_lt_iff hε]
  refine forall_congr' (fun j => ?_)
  have ht := hn j
  have hd : 1 < j.val.index n := by unfold Line.index;omega
  have hr : RealGerm (ratio E (j.val.index n)) := by intro z;simp [ratio,raw_symm]
  have ha : 1/2 < K.lo := by linarith [K.low]
  rw [and_iff_right ht,← Y.matches_iff j hε (ratio_hol s hd) hr,ratio_diff s ha j ht]
  let A := reflectTimes K T R
  change ‖A.centered E (extended J) n (frontIndex j) -
    A.centered E (extended J) n (backIndex j) - (Y.vector j - A.correction E)‖ < ε ↔ _
  rw [sub_sub_eq_add_sub]

end Prescription

end Degree
