import Degree.AllRadii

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

variable {D : ℕ → ℂ → ℂ} {d : ℤ} {F : ℝ → ℝ}

lemma success_mono (D : ℕ → ℂ → ℂ) (d : ℤ) : Monotone (Y.success D d) := by
  intro x y h n hn j
  obtain ⟨ha,hb,hc⟩ := hn j
  exact ⟨ha,hb.trans_le h,fun t ht r hr => (hc t ht r hr).trans_le h⟩

lemma nonpositive (ht : ε ≤ 0) (D : ℕ → ℂ → ℂ) (d : ℤ) (n : ℕ) :
    ¬ Y.success D d ε n := by
  intro hn
  obtain ⟨j,hj⟩ := Y.nonempty
  have hx := (hn ⟨j,hj⟩).2.1
  exact ((Real.iSup_nonneg (fun _ => norm_nonneg _)).trans_lt hx).not_ge ht

lemma uniform_law (h : Profile F) (r : WindowRate β) (he : e < 2)
    (hl : ∀ x > 0, WindowLimit β e (Y.success D d x) (F x)) :
    UniformLaw β e (Y.success D d) F := by
  apply law_all h (Y.success_mono D d) _ r he
  intro x
  rcases lt_or_ge 0 x with hx|hx
  · exact hl _ hx
  have hh : WindowLimit β e (fun _ => False) 0 := by
    intro δ hd
    apply Eventually.of_forall
    intro N H _
    simpa [hits] using hd
  rw [h.zero _ hx]
  exact hh.transport (Eventually.of_forall fun n => by simp [Y.nonpositive hx D d n])

theorem center_profile (s : SmoothPrime E) (C : CM.Points E) (r : WindowRate β)
    (ha : leftEdge β < K.lo) (he : e < 2) :
    Profile (Y.proportion E e) ∧ UniformLaw β e (Y.success (center E) 0) (Y.proportion E e) := by
  have hh : Profile (Y.proportion E e) :=
    profile (fun j : J => (reflectTimes K T R).coordinate E e j) s C r ha
      Y.nonempty (fun j => (Y.allowed j).2)
  exact ⟨hh,Y.uniform_law hh r he (fun _ hx => Y.center_limit s C r ha he hx)⟩

theorem ratio_profile (s : SmoothPrime E) (C : CM.Points E) (r : WindowRate β)
    (ha : leftEdge β < K.lo) (he : e < 2) :
    Profile (Y.ratioProportion E e) ∧
    UniformLaw β e (Y.success (ratio E) 1) (Y.ratioProportion E e) := by
  have hh : Profile (Y.ratioProportion E e) :=
    profile (fun j : J => (reflectTimes K T R).consecutive E e j) s C r ha
      Y.nonempty (fun j => (Y.shifted_aim E j).2)
  exact ⟨hh,Y.uniform_law hh r he (fun _ hx => Y.ratio_limit s C r ha he hx)⟩

end Prescription

end Degree
