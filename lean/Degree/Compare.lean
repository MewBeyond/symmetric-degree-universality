import Degree.Prescription

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Panel

lemma inhabited (K : Panel) : Nonempty K.body := by
  refine ⟨⟨(K.lo:ℂ),?_⟩⟩
  simp only [mem,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨⟨le_rfl,K.width.le⟩,neg_nonpos.mpr K.tall.le,K.tall.le⟩

end Panel

namespace Prescription
variable {K : Panel} {J : Finset Line} {T : Finset ℝ} {R : ℕ}
  (Y : Prescription K J T R) {ε : ℝ}

def matchesAt (j : J) (f : ℂ → ℂ) (ε : ℝ) :=
  (⨆ s : K.body, ‖f s - Y.g j s‖) < ε ∧
  ∀ t ∈ T, ∀ r ≤ R, ‖iteratedDeriv r f (slot t) - Y.c j t r‖ < ε

def success (F : ℕ → ℂ → ℂ) (d₀ : ℤ) (ε : ℝ) (n : ℕ) :=
  ∀ j : J, d₀ < j.val.eval n ∧ Y.matchesAt j (F (j.val.index n)) ε

lemma translate (j : J) {f : ℂ → ℂ} (h : DifferentiableOn ℂ f (half (1/2)))
    (hc : ‖(reflectTimes K T R).read f - Y.vector j‖ < ε) :
    Y.matchesAt j f ε := by
  let A := reflectTimes K T R
  let v := A.read f - Y.vector j
  have hv : ‖v‖ < ε := hc
  rw [Prod.norm_def,max_lt_iff] at hv
  have h0 : 1/2 < K.lo := by linarith [K.low]
  have hf : ContinuousOn f K.body := (Arena.seen (A:=A) h0 h).1.continuousOn
  constructor
  · haveI := K.inhabited
    apply lt_of_le_of_lt _ hv.1
    apply ciSup_le
    intro s
    have ht := (K.view f - K.view (Y.g j)).norm_coe_le_norm s
    rw [ContinuousMap.sub_apply,Panel.view_at hf,Panel.view_at (Y.hol j).continuousOn] at ht
    exact ht
  intro t ht r hr
  let u : A.Tag := (⟨t,mem_union_left _ ht⟩,⟨r,Nat.lt_succ_of_le hr⟩)
  have he := (norm_le_pi_norm v.2 u).trans_lt hv.2
  change ‖iteratedDeriv r f (slot t) - Y.extendedSlot j t r‖ < ε at he
  rwa [extendedSlot,if_pos (Y.nn t ht)] at he

end Prescription

end Degree
