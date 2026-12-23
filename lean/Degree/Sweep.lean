import Degree.Liouville

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Panel

variable {K : Panel} {g : ℂ → ℂ} {z : ℂ}

def sweep (K : Panel) (g : ℂ → ℂ) (z : ℂ) := K.view (fun s => g (s+z))

lemma sweep_hol {U : Set ℂ} (hu : IsOpen U)
    (h : ∀ z ∈ U, ∀ s ∈ K.body, AnalyticAt ℂ g (s+z)) :
    AnalyticOnNhd ℂ (K.sweep g) U := by
  apply view_hol hu (F:=fun z s => g (s+z))
  · intro z hz s hs
    exact (h z hz s hs).continuousAt.comp (f:=fun w : ℂ × ℂ => w.2+w.1) (x:=(z,s))
      (continuousAt_snd.add continuousAt_fst)
  · intro z hz s hs
    exact (h z hz s hs).comp (f:=fun w => s+w) (analyticAt_const.add analyticAt_id)

lemma sweep_cont (h : ∀ s ∈ K.body, AnalyticAt ℂ g (s+z)) :
    ContinuousOn (fun s => g (s+z)) K.body := fun s hs =>
  ((h s hs).continuousAt.comp (f:=fun w => w+z) (x:=s)
    (continuousAt_id.add continuousAt_const)).continuousWithinAt

lemma far_re (hz : 1 < z.re) {s : ℂ} (hs : s ∈ K.body) : 1 < (s+z).re := by
  rw [Complex.add_re]
  linarith [hs.1.1,K.low]

lemma sweep_poles (L : K.Dual) (hz : 1 < z.re)
    {t : Finset ℂ} (ht : ∀ a ∈ t, a.re < 1) {H : ℂ → ℂ}
    (hu : ∀ s ∈ K.body, AnalyticAt ℂ H (s+z)) {m : ℂ → ℕ}
    (hr : ∀ w : ℂ, 1 < w.re → zLog w = (w-1)⁻¹ - (H w + ∑ a ∈ t, (m a:ℂ)*(w-a)⁻¹)) :
    L (K.sweep zLog z) = cauchy L z - (L (K.sweep H z) + stepSum t m (cauchy L) z) := by
  let J := fun (a : ℂ) (s : ℂ) => (m a:ℂ) * kernel (z+(1-a)) s
  have hd (a : ℂ) (ha : a ∈ t) : z+(1-a) ∈ K.safe := K.far
    (by rw [Complex.add_re,Complex.sub_re,Complex.one_re];linarith [ht _ ha])
  have hj (a : ℂ) (ha : a ∈ t) : ContinuousOn (J a) K.body :=
    continuousOn_const.mul (kernel_cont (hd a ha))
  have he : Set.EqOn (fun s => zLog (s+z))
      (fun s => kernel z s - (H (s+z) + ∑ a ∈ t, J a s)) K.body := by
    intro s hs
    dsimp only
    rw [hr _ (far_re hz hs),kernel]
    congr 2
    exact sum_congr rfl fun a _ => by
      unfold J kernel
      rw [
        show s+(z+(1-a))-1 = s+z-a by ring]
  have hc := sweep_cont (fun s (hs : s ∈ K.body) => zLog_analytic (far_re hz hs))
  rw [sweep,view_congr hc he,view_sub (kernel_cont (K.far hz))
      ((sweep_cont hu).add (continuousOn_finset_sum t hj)),
    view_add (sweep_cont hu) (continuousOn_finset_sum t hj),view_sum hj,
    map_sub,map_add,map_sum]
  congr 2
  refine sum_congr rfl fun a ha => ?_
  unfold J
  rw [view_mul (kernel_cont (hd _ ha)),map_smul]
  rfl

end Panel

/-- A test of the zeta logarithmic derivative which is regular throughout
the door kills all functions holomorphic on a neighbourhood of the panel. -/
theorem Panel.interior {K : Panel} {L : K.Dual}
    {A : ℂ → ℂ} (hA : AnalyticOnNhd ℂ A K.door)
    (he : ∀ z ∈ K.door, 1 < z.re → L (K.sweep zLog z) = A z)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g K.body) : L (K.view g) = 0 := by
  have hc := (K.compact.prod K.door_compact).image (continuous_fst.add continuous_snd)
  obtain ⟨t,m,H,ht,hH,hp⟩ := poles_on hc
  have hu (z : ℂ) (hz : z ∈ K.door) (s : ℂ) (hs : s ∈ K.body) :
      AnalyticAt ℂ H (s+z) := hH _ ⟨(s,z),⟨hs,K.door_closed hz⟩,rfl⟩
  have hv := Panel.sweep_hol K.door_open hu
  have hb : AnalyticOnNhd ℂ (fun z => A z + L (K.sweep H z)) K.door :=
    fun z hz => (hA z hz).add ((L.analyticAt _).comp (hv z hz))
  have hr (z : ℂ) (hz : z ∈ K.door) (h1 : 1 < z.re) :
      Panel.cauchy L z = A z + L (K.sweep H z) + Panel.stepSum t m (Panel.cauchy L) z := by
    rw [← he z hz h1,Panel.sweep_poles L h1 ht (hu z hz) hp]
    ring
  obtain ⟨F,hf,h⟩ := Panel.continue_transform (Panel.cauchy_hol L) ht hb hr
  exact Panel.annihilate hf h hg

end Degree
