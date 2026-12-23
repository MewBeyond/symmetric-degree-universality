import Degree.Lift

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Panel
variable {K : Panel} {f g : ℂ → ℂ}

abbrev Screen (K : Panel) := C(K.body,ℂ)

/-- The value of this totalized restriction is used only for
functions continuous on the rectangle. -/
def view (K : Panel) (f : ℂ → ℂ) : K.Screen :=
  if h : ContinuousOn f K.body then ⟨_,continuousOn_iff_continuous_restrict.mp h⟩ else 0

lemma view_at (h : ContinuousOn f K.body) (x : K.body) : K.view f x = f x := by
  rw [view,dif_pos h]
  rfl

lemma view_const (K : Panel) (c : ℂ) :
    K.view (fun _ => c) = ContinuousMap.const K.body c := by
  ext x
  rw [view_at continuousOn_const]
  rfl

lemma view_congr (h : ContinuousOn f K.body) (he : Set.EqOn f g K.body) :
    K.view f = K.view g := by
  ext x
  rw [view_at h,view_at (h.congr he.symm),he x.property]

lemma view_add (h : ContinuousOn f K.body) (hg : ContinuousOn g K.body) :
    K.view (fun x => f x+g x) = K.view f + K.view g := by
  ext x
  rw [view_at (h.add hg),ContinuousMap.add_apply,view_at h,view_at hg]

lemma view_sub (h : ContinuousOn f K.body) (hg : ContinuousOn g K.body) :
    K.view (fun x => f x-g x) = K.view f - K.view g := by
  ext x
  rw [view_at (h.sub hg),ContinuousMap.sub_apply,view_at h,view_at hg]

lemma view_mul (h : ContinuousOn f K.body) (c : ℂ) :
    K.view (fun x => c*f x) = c • K.view f := by
  ext x
  rw [view_at (continuousOn_const.mul h),ContinuousMap.smul_apply,view_at h,smul_eq_mul]

lemma view_sum {ι : Type} {t : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ t, ContinuousOn (F i) K.body) :
    K.view (fun x => ∑ i ∈ t, F i x) = ∑ i ∈ t, K.view (F i) := by
  ext x
  rw [view_at (continuousOn_finset_sum _ h),ContinuousMap.sum_apply]
  exact sum_congr rfl fun i hi => (view_at (h _ hi) _).symm

lemma view_hol {U : Set ℂ} (hu : IsOpen U) {F : ℂ → ℂ → ℂ}
    (h : ∀ z ∈ U, ∀ s ∈ K.body, ContinuousAt (Function.uncurry F) (z,s))
    (hd : ∀ z ∈ U, ∀ s ∈ K.body, AnalyticAt ℂ (fun w => F w s) z) :
    AnalyticOnNhd ℂ (fun z => K.view (F z)) U := by
  have hx (z : ℂ) (hz : z ∈ U) : ContinuousOn (F z) K.body :=
    fun s hs => ((h _ hz s hs).comp (f:=fun s => (z,s))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  apply lift_hol hu
  · rw [continuousOn_iff_continuous_restrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hc : Continuous (fun x : U × K.body => ((x.1:ℂ),(x.2:ℂ))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    apply (continuous_iff_continuousAt.mpr (fun x : U × K.body =>
      (h _ x.1.property _ x.2.property).comp
        (f:=fun x : U × K.body => ((x.1:ℂ),(x.2:ℂ))) (hc.continuousAt (x:=x)))).congr
    exact fun x => (view_at (hx _ x.1.property) x.2).symm
  · intro x z hz
    apply (hd z hz _ x.property).congr
    filter_upwards [hu.mem_nhds hz] with w hw
    exact (view_at (hx w hw) x).symm

end Panel

end Degree
