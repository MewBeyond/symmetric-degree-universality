import Degree.Accumulation

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
variable {E : Curve} {K : Set ℂ}

def prefixSum (E : Curve) (d b : ℕ) (s : ℂ) :=
  ∑ p ∈ range (limitAt b), cutoff b p * ordWave E d p s

lemma compact_error (h : SmoothPrime E) (hk : IsCompact K) (hu : K ⊆ half (5/6)) :
    ∃ B > (0:ℝ), ∀ d : ℕ, 0 < d → ∃ b : ℕ, ∀ s ∈ K,
      ‖center E d s - prefixSum E d b s‖ ≤ B := by
  have hu' : K ⊆ half (3/4) := fun s hs =>
    show 3/4 < s.re by linarith [show 5/6 < s.re from hu hs]
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn ((fixed_hol h.spike).continuousOn.mono hu')
  obtain ⟨σ,_,hσ,_,hb⟩ := compact_margin hk hu
  have hp : 0 ≤ ∑' u, strongCost σ u := tsum_nonneg (strong_nn σ)
  refine ⟨|A|+1+∑' u, strongCost σ u,by positivity,fun d hd => ?_⟩
  have hm := (tendstoLocallyUniformlyOn_iff_forall_isCompact (open_half _)).mp
    (ord_normal_main h hd).locally K hu' hk
  obtain ⟨b,hb'⟩ := (tendsto_finset_range.eventually
    (Metric.tendstoUniformlyOn_iff.mp hm 1 one_pos)).exists
  refine ⟨b,fun s hs => ?_⟩
  have ha := hb' s hs
  rw [dist_eq_norm] at ha
  rw [center_repr h hd (hu hs),prefixSum,← ord_to_cutoff,add_sub_right_comm,add_sub_assoc]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ha.le)) ?_)
  · simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact (hA s hs).trans (le_abs_self _)
  · have hm' (u : Pair) := ord_cost E d hσ (hb s hs).1 u
    have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm' (strong_sum hσ)
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hm' (strong_sum hσ))

theorem right_bound (h : SmoothPrime E) (c : CM.Points E)
    (hk : IsCompact K) (hu : K ⊆ half 1) :
    ∃ B : ℝ, ∀ d : ℕ, 0 < d → ∀ s ∈ K, ‖center E d s‖ ≤ B := by
  obtain ⟨σ,_,hσ,_,hb⟩ := compact_margin hk hu
  obtain ⟨B,_,hB⟩ := compact_error h hk (fun s hs =>
    show 5/6 < s.re by linarith [(hb s hs).1])
  refine ⟨B+∑' p, bodyCost E σ p,fun d hd s hs => ?_⟩
  obtain ⟨b,he⟩ := hB d hd
  refine (norm_le_norm_sub_add (center E d s) (prefixSum E d b s)).trans
    (add_le_add (he _ hs) ?_)
  refine le_trans ?_ ((body_sum (h.mass c) hσ).sum_le_tsum
    (range (limitAt b)) (fun p _ => body_nn _ _ _))
  refine norm_sum_le_of_le _ fun p _ => ?_
  rw [norm_mul,Complex.norm_real,norm_of_nonneg (cutoff_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_le _ _)).trans
    (ordWave_cost _ _ _ (hb s hs).1)

end Degree
