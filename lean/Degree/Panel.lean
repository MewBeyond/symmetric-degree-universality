import Degree.Atom

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Nondegenerate symmetric rectangle for the support theorem. -/
structure Panel where
  lo : ℝ
  hi : ℝ
  radius : ℝ
  low : 3/4 < lo
  width : lo < hi
  high : hi < 1
  tall : 0 < radius

namespace Panel

variable (K : Panel)

def body := Set.Icc K.lo K.hi ×ℂ Set.Icc (-K.radius) K.radius

lemma mem (z : ℂ) : z ∈ K.body ↔
    (K.lo ≤ z.re ∧ z.re ≤ K.hi) ∧ (-K.radius ≤ z.im ∧ z.im ≤ K.radius) := Iff.rfl

lemma compact : IsCompact K.body := isCompact_Icc.reProdIm isCompact_Icc

instance instCompact : CompactSpace K.body := isCompact_iff_compactSpace.mp K.compact

lemma body_half : K.body ⊆ half (3/4) :=
  fun _ h => K.low.trans_le h.1.1

lemma conj_mem {s : ℂ} (h : s ∈ K.body) : conj s ∈ K.body := by
  rw [mem] at *
  simpa using (show (K.lo ≤ s.re ∧ s.re ≤ K.hi) ∧
    (-K.radius ≤ -s.im ∧ -s.im ≤ K.radius) from
      ⟨h.1,neg_le_neg h.2.2,neg_le.mp h.2.1⟩)

def safe := {z : ℂ | 1-z ∉ K.body}

def door := Set.Ioo (0:ℝ) 2 ×ℂ Set.Ioo (-K.radius-1) (K.radius+1)

def closedDoor := Set.Icc (0:ℝ) 2 ×ℂ Set.Icc (-K.radius-1) (K.radius+1)

lemma door_compact : IsCompact K.closedDoor := isCompact_Icc.reProdIm isCompact_Icc

lemma door_mem (z : ℂ) : z ∈ K.door ↔
    (0 < z.re ∧ z.re < 2) ∧ (-K.radius - 1 < z.im ∧ z.im < K.radius + 1) := Iff.rfl

lemma door_closed : K.door ⊆ K.closedDoor :=
  fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.1.le,h.2.2.le⟩

lemma door_open : IsOpen K.door := isOpen_Ioo.reProdIm isOpen_Ioo

lemma safe_open : IsOpen K.safe := K.compact.isClosed.isOpen_compl.preimage
  (continuous_const.sub continuous_id)

lemma safe_iff (z : ℂ) : z ∈ K.safe ↔
    (1-K.lo < z.re ∨ K.radius < z.im ∨ z.im < -K.radius ∨ z.re < 1-K.hi) := by
  change 1-z ∉ K.body ↔ _
  rw [mem]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  constructor
  · contrapose!
    rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro (h|h|h|h) ⟨⟨h1,h2⟩,h3,h4⟩ <;> linarith

lemma far {z : ℂ} (h : 1 < z.re) : z ∈ K.safe :=
  (K.safe_iff z).mpr (Or.inl (by linarith [K.low]))

lemma door_covers {z : ℂ} (h : z ∉ K.safe) : z ∈ K.door := by
  rw [safe_iff] at h
  push Not at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  rw [door_mem]
  exact ⟨⟨by linarith [K.high],by linarith [K.low]⟩,by linarith,by linarith⟩

lemma door_convex : Convex ℝ K.door :=
  ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

end Panel

end Degree
