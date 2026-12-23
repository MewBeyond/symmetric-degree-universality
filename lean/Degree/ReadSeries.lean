import Degree.Reading

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma locally_order {ι : Type} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {U : Set ℂ} {l : Filter ι} (hu : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (h : TendstoLocallyUniformlyOn F f l U)
    (r : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv r (F i)) (iteratedDeriv r f) l U := by
  induction r with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ r ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Eventually.of_forall fun i z hz =>
      (iter_analytic ((hF i).analyticOnNhd hu z hz) r).differentiableAt.differentiableWithinAt) hu

namespace Arena

variable {A : Arena} {ι : Type} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}

lemma read_limit {U : Set ℂ} {l : Filter ι} [l.NeBot] (hu : IsOpen U)
    (hk : A.region ⊆ U) (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (h : TendstoLocallyUniformlyOn F f l U) :
    Tendsto (fun i => A.read (F i)) l (𝓝 (A.read f)) := by
  have hs : A.K.body ⊆ U := fun _ hx => hk (Or.inl hx)
  have hf := (h.differentiableOn (Eventually.of_forall hF) hu).continuousOn.mono hs
  apply Tendsto.prodMk_nhds
  · rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
    have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact hu).mp h _ hs A.K.compact
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with i hi
    intro x
    rw [Panel.view_at hf,Panel.view_at ((hF i).continuousOn.mono hs)]
    exact hi x x.property
  · exact tendsto_pi_nhds.mpr fun i =>
      (locally_order hu hF h i.2.val).tendsto_at (hk (Or.inr ⟨_,i.1.property,rfl⟩))

theorem read_series {a : ℝ} (ha : a < A.K.lo)
    (h : Normal a F) (hF : ∀ i, DifferentiableOn ℂ (F i) (half a)) :
    HasSum (fun i => A.read (F i)) (A.read (fun s => ∑' i, F i s)) := by
  have hl := read_limit (open_half a) (A.inside ha)
    (fun t : Finset ι => DifferentiableOn.fun_sum (fun i _ => hF i)) h.locally
  exact hl.congr' (Eventually.of_forall fun _ => read_sum fun i _ => seen ha (hF i))

end Arena

end Degree
