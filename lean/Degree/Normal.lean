import Degree.Atom
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-! Normal convergence, with simultaneous real-part and radius bounds. -/

lemma compact_margin {a : ℝ} {K : Set ℂ} (hk : IsCompact K) (hu : K ⊆ half a) :
    ∃ σ R : ℝ, a < σ ∧ 0 < R ∧ ∀ z ∈ K, σ ≤ z.re ∧ ‖z‖ ≤ R := by
  rcases Set.eq_empty_or_nonempty K with e|he
  · exact ⟨a+1,1,by linarith, one_pos,by simp [e]⟩
  obtain ⟨z,hz,h⟩ := hk.exists_isMinOn he Complex.continuous_re.continuousOn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f:=id) continuousOn_id
  exact ⟨z.re,max 1 B,hu hz,by positivity,fun w hw =>
    ⟨h hw,(hB _ hw).trans (le_max_right _ _)⟩⟩

variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {a : ℝ} {f : ι → ℂ → V}

def Normal (a : ℝ) (f : ι → ℂ → V) : Prop :=
  ∀ σ R : ℝ, a < σ → 0 < R → ∃ u : ι → ℝ, Summable u ∧
    ∀ i z, σ ≤ z.re → ‖z‖ ≤ R → ‖f i z‖ ≤ u i

omit [NormedSpace ℂ V] in
lemma Normal.sum (h : Normal a f) {z : ℂ} (hz : a < z.re) :
    Summable (fun i => f i z) := by
  obtain ⟨u,hu,hb⟩ := h _ (‖z‖+1) hz (by positivity)
  exact Summable.of_norm_bounded hu fun _ => hb _ _ le_rfl (by linarith)

omit [NormedSpace ℂ V] [CompleteSpace V] in
lemma Normal.compact (h : Normal a f) {K : Set ℂ} (hk : IsCompact K)
    (hu : K ⊆ half a) :
    ∃ u : ι → ℝ, Summable u ∧ ∀ i z, z ∈ K → ‖f i z‖ ≤ u i := by
  obtain ⟨σ,R,hs,hr,hk'⟩ := compact_margin hk hu
  obtain ⟨u,hb,he⟩ := h _ _ hs hr
  exact ⟨u,hb,fun i z hz => he i z (hk' z hz).1 (hk' z hz).2⟩

omit [NormedSpace ℂ V] in
lemma Normal.locally (h : Normal a f) :
    TendstoLocallyUniformlyOn (fun t : Finset ι => fun z => ∑ i ∈ t, f i z)
      (fun z => ∑' i, f i z) atTop (half a) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (open_half a)]
  intro K hu hk
  obtain ⟨u,hb,he⟩ := h.compact hk hu
  exact tendstoUniformlyOn_tsum hb he

theorem Normal.hol (h : Normal a f)
    (hd : ∀ i, DifferentiableOn ℂ (f i) (half a)) :
    DifferentiableOn ℂ (fun z => ∑' i, f i z) (half a) := by
  apply h.locally.differentiableOn _ (open_half _)
  exact Eventually.of_forall fun t => DifferentiableOn.fun_sum (fun i _ => hd i)

end Degree
