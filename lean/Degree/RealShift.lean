import Degree.ComparisonLaw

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

/-- Translate on the rectangle only. -/
def move (t : ℝ) : Prescription K J T R where
  nonempty := Y.nonempty
  nn := Y.nn
  g j s := Y.g j s + t
  c := Y.c
  hol _ := (Y.hol _).add analyticOnNhd_const
  symm j z hz := by simp [Y.symm j z hz]
  reality := Y.reality

lemma shifted_length {t : ℝ} (ht : 0 ≤ t) (j : J) :
    ‖(Y.move t).vector j - Y.vector j‖ = t := by
  have he (s : K.body) : ‖(K.view ((Y.move t).g j) - K.view (Y.g j)) s‖ = t := by
    rw [ContinuousMap.sub_apply,Panel.view_at ((Y.move t).hol j).continuousOn,
      Panel.view_at (Y.hol j).continuousOn]
    simp [move,abs_of_nonneg ht]
  have hi := K.inhabited
  have hv : ‖K.view ((Y.move t).g j) - K.view (Y.g j)‖ = t := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    simp_rw [he]
    exact ciSup_const
  have hw : ((Y.move t).vector j).2 = (Y.vector j).2 := rfl
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,hw,sub_self,norm_zero]
  change max ‖K.view ((Y.move t).g j) - K.view (Y.g j)‖ 0 = _
  rw [hv,max_eq_left ht]

lemma shifted_bracket {D : ℕ → ℂ → ℂ} {d : ℤ}
    (hf : ∀ j : J, DifferentiableOn ℂ (D (j.val.index n)) (half (1/2)) ∧
      RealGerm (D (j.val.index n))) {x y t : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (hl : x + ε ≤ t) (hu : t + ε ≤ y)
    (hs : (Y.move t).success D d ε n) :
    Y.success D d y n ∧ ¬Y.success D d x n := by
  let z : (reflectTimes K T R).Vectors J :=
    fun j => (reflectTimes K T R).read (D (j.val.index n))
  have hv (j : J) : ‖z j - (Y.move t).vector j‖ < ε :=
    ((Y.move t).matches_iff _ hε (hf j).1 (hf j).2).mpr (hs j).2
  constructor
  · intro j
    refine ⟨(hs j).1,Y.translate j (hf j).1 ?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub (z j) ((Y.move t).vector j) (Y.vector j)).trans_lt
      (by linarith [hv j,Y.shifted_length ht j])
  · intro hx
    have hp : 0 < x := lt_of_not_ge (fun h => Y.nonpositive h _ _ _ hx)
    obtain ⟨i,hi⟩ := Y.nonempty
    let j : J := ⟨i,hi⟩
    have hb : ‖z j - Y.vector j‖ < x := (Y.matches_iff _ hp (hf j).1 (hf j).2).mpr (hx j).2
    have hh := norm_sub_le_norm_sub_add_norm_sub ((Y.move t).vector j) (z j) (Y.vector j)
    rw [Y.shifted_length ht,norm_sub_rev _ (z j)] at hh
    linarith [hv j]

end Prescription

end Degree
