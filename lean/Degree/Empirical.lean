import Degree.Average

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Random
open scoped NNReal

namespace Arena

variable {A : Arena} {J : Finset Line} {E : Curve}
  {e : ℕ} {β : ℝ} {K : ℝ≥0} {B : ℝ} {f : A.Vectors J → ℝ}

/-- Uniform limit for every bounded Lipschitz statistic on the whole tuple. -/
theorem empirical (s : SmoothPrime E) (C : CM.Points E) (r : WindowRate β)
    (ha : leftEdge β < A.K.lo) (e : ℕ) (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ B) :
    OnRuns J β e (fun n => f (A.centered E J n)) (∫ z, f (A.model E J e z) ∂law) := by
  intro δ hd
  obtain ⟨Γ⟩ := rims_exist ha
  let ε := δ/3
  have he : 0 < ε := by unfold ε;positivity
  have hl : 0 < (K:ℝ)+1 := by positivity
  have hi := model_integrals Γ (s.mass C) r e hf.continuous hb
  obtain ⟨k,hk,hγ⟩ := ((empirical_energy Γ s C r ha J (div_pos he hl)).and
    ((Metric.tendsto_nhds.mp hi) _ he)).exists
  rw [Real.dist_eq] at hγ
  have hw := cylinder_weyl (E:=E) ((A.preview_dep E J e k).map hf.continuous)
    (fun p hp => (band_mem.mp hp).2) he
  filter_upwards [hw] with H hH
  intro N l R
  have hu := sum_error hf (x:=fun i => A.centered E J (step e l i))
    (y:=fun i => A.preview E J e k (spin E ^ i * spin E ^ l)) (div_pos he hl) (hk R)
  have hh : (K:ℝ)*(ε/(K+1:ℝ)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ hl]
    linarith
  have hu' := hu.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg H))
  have hq := hH (spin E ^ l)
  have hv := mul_le_mul_of_nonneg_left hγ.le (Nat.cast_nonneg H)
  rw [show ∀ y : ℝ, H*|y| = |H*y| by intro y;rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg H : (0:ℝ) ≤ H)],mul_sub] at hv
  unfold visits at hq
  have hr : (H:ℝ)*δ = H*ε+H*ε+H*ε := by unfold ε;ring
  rw [hr]
  rw [abs_le] at hu' hq hv ⊢
  constructor <;> linarith

end Arena

end Degree
