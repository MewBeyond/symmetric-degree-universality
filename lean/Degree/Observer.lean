import Degree.Reading

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena
variable {A : Arena}

def shiftRead (A : Arena) (g : ℂ → ℂ) (z : ℂ) := A.read (fun s => g (s+z))

lemma shift_hol {U : Set ℂ} {g : ℂ → ℂ} (hu : IsOpen U)
    (h : ∀ z ∈ U, ∀ s ∈ A.region, AnalyticAt ℂ g (s+z)) :
    AnalyticOnNhd ℂ (A.shiftRead g) U := by
  intro z hz
  have h0 := Panel.sweep_hol (K:=A.K) hu
    (fun z hz s hs => h z hz s (Or.inl hs)) _ hz
  refine h0.prod (g:=fun w => A.jets (fun s => g (s+w))) ?_
  have hh (i : A.Tag) : AnalyticAt ℂ
      (fun w => iteratedDeriv i.2.val g (slot i.1.val+w)) z :=
    (iter_analytic (h _ hz _ (Or.inr ⟨i.1.val,i.1.property,rfl⟩)) _).comp
      (f:=fun w => slot i.1.val + w) (analyticAt_const.add analyticAt_id)
  unfold jets
  simp_rw [iteratedDeriv_comp_add_const]
  exact AnalyticAt.pi hh

def front (L : A.Obs) : A.K.Dual :=
  L.comp (ContinuousLinearMap.inl ℂ _ _)

def back (L : A.Obs) : A.Jets →L[ℂ] ℂ :=
  L.comp (ContinuousLinearMap.inr ℂ _ _)

lemma pair_eval (L : A.Obs) (v : A.Space) :
    L v = front L v.1 + back L v.2 := by
  change L v = L (v.1,0) + L (0,v.2)
  rw [← map_add]
  simp

lemma jets_hol (A : Arena) :
    AnalyticOnNhd ℂ (fun z => A.jets (fun s => zLog (s+z))) (half 0) := by
  intro z hz
  unfold jets
  simp_rw [iteratedDeriv_comp_add_const]
  apply AnalyticAt.pi
  intro i
  have hw : 1 < (slot i.1.val+z).re := by rw [Complex.add_re,slot_re];exact lt_add_of_pos_right _ hz
  exact (iter_analytic (zLog_analytic hw) _).comp (f:=fun w => slot i.1.val + w)
    (analyticAt_const.add analyticAt_id)

def frontNull (L : A.Obs) := ∀ g : ℂ → ℂ,
  AnalyticOnNhd ℂ g A.K.body → front L (A.K.view g) = 0

lemma front_test (L : A.Obs) {T : ℂ → ℂ} (ht : AnalyticOnNhd ℂ T (half 0))
    (he : ∀ z : ℂ, 1 < z.re → L (A.shiftRead zLog z) = T z) : frontNull L := by
  intro g hg
  have hu : AnalyticOnNhd ℂ
      (fun z => T z - back L (A.jets (fun s => zLog (s+z)))) A.K.door :=
    fun z hz => (ht _ hz.1.1).sub (((back L).analyticAt _).comp (A.jets_hol _ hz.1.1))
  refine Panel.interior hu (fun z _ hz => ?_) hg
  rw [← he z hz,pair_eval,shiftRead,read,add_sub_cancel_right]
  rfl

end Arena

end Degree
