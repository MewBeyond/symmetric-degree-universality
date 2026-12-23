import Degree.Ratios

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Data on nonnegative ordinates. Entries away from the indicated finite
sets are immaterial. Symmetry of the germs is needed only on the panel. -/
structure Prescription (K : Panel) (J : Finset Line) (T : Finset ℝ) (R : ℕ) where
  nonempty : J.Nonempty
  nn : ∀ t ∈ T, 0 ≤ t
  g : J → ℂ → ℂ
  c : J → ℝ → ℕ → ℂ
  hol : ∀ j, AnalyticOnNhd ℂ (g j) K.body
  symm : ∀ j, ∀ s ∈ K.body, g j (conj s) = conj (g j s)
  reality : 0 ∈ T → ∀ j, ∀ r ≤ R, conj (c j 0 r) = c j 0 r

def reflectTimes (K : Panel) (T : Finset ℝ) (R : ℕ) : Arena where
  K := K
  times := T ∪ T.image Neg.neg
  stable := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [neg_neg]
      exact mem_union_left _ hx
  order := R

namespace Prescription
variable {K : Panel} {J : Finset Line} {T : Finset ℝ} {R : ℕ}
  (Y : Prescription K J T R)

def extendedSlot (j : J) (t : ℝ) (r : ℕ) :=
  if 0 ≤ t then Y.c j t r else conj (Y.c j (-t) r)

lemma zero_slot (h : (0:ℝ) ∈ (reflectTimes K T R).times) : (0:ℝ) ∈ T := by
  simpa [reflectTimes] using h

lemma slot_conjugate (j : J) {t : ℝ} (ht : t ∈ (reflectTimes K T R).times)
    {r : ℕ} (hr : r ≤ R) :
    conj (Y.extendedSlot j (-t) r) = Y.extendedSlot j t r := by
  rcases lt_trichotomy t 0 with h|h|h
  · simp [extendedSlot,h.not_ge,h.le]
  · subst t
    simp [extendedSlot,Y.reality (zero_slot ht) j r hr]
  · simp [extendedSlot,h.le,h.not_ge]

def vector : (reflectTimes K T R).Vectors J := fun j =>
  (K.view (Y.g j),fun i => Y.extendedSlot j i.1.val i.2.val)

lemma allowed : (reflectTimes K T R).admissible Y.vector := by
  intro j
  refine ⟨⟨_,Y.hol j,rfl⟩,Prod.ext ?_ ?_⟩
  · apply ContinuousMap.ext
    intro s
    change conj (K.view (Y.g j) ⟨conj s.val,K.conj_mem s.property⟩) = K.view (Y.g j) s
    simp only [Panel.view_at (Y.hol j).continuousOn,Y.symm j s.val s.property,
      starRingEnd_self_apply]
  · funext i
    exact Y.slot_conjugate j i.1.property (Nat.le_of_lt_succ i.2.isLt)

end Prescription

end Degree
