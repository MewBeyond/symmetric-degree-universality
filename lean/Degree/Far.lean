import Degree.RunEnergy

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

namespace Arena
variable {J : Finset Line} {E : Curve} {A : Arena}
  {β ε : ℝ}

theorem far_one (Γ : A.Rims (leftEdge β)) (h : SmoothPrime E) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < A.K.lo) (j : J) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ {N H l e}, Run J β N H l e →
      (∑ i ∈ range H, ‖A.farPart E J k (step e l i) j‖^2) ≤ H * ε := by
  obtain ⟨D,hD,hb⟩ := run_energy Γ h C r j
  obtain ⟨a,ht⟩ := sum_tail (scale_sum Γ.margin) (sqrt_pos.mpr (div_pos he hD))
  filter_upwards [eventually_ge_atTop a] with k hk
  intro N H l e R
  have hp := pool_tail (scale_pos β Γ.σ)
    (v:=fun b i => A.read (ordinary E b (j.val.index (step e l i))))
    (s:=range H) (D:=H*D) (by positivity) (hb R)
    (fun i _ => series_run h r ha R j i)
    (a:=k) (δ:=√(ε/D)) (fun t hh => ht t (fun _ hi => hk.trans (hh _ hi)))
  rw [sq_sqrt (by positivity),mul_assoc,mul_div_cancel₀ _ hD.ne'] at hp
  exact hp

/-- The cutoff can be made arbitrarily large before choosing the window. -/
theorem far_energy (Γ : A.Rims (leftEdge β)) (h : SmoothPrime E) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < A.K.lo) (J : Finset Line) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ {N H l e}, Run J β N H l e →
      (∑ i ∈ range H, ‖A.farPart E J k (step e l i)‖^2) ≤ H * ε := by
  let d := ε / ((J.card:ℝ)+1)
  have hd : 0 < d := by unfold d;positivity
  have ht := Filter.eventually_all.mpr fun j : J => far_one Γ h C r ha j hd
  filter_upwards [ht] with k hk
  intro N H l e R
  apply le_trans (sum_le_sum (fun i _ => all_parts (A.farPart E J k (step e l i))))
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun j _ => hk j R))
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ((J.card:ℝ)+1)*d := mul_le_mul_of_nonneg_right (by linarith) hd.le
    _ = _ := mul_div_cancel₀ _ (by positivity)

end Arena

end Degree
