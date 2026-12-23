import Degree.SampleModel

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Random
open scoped NNReal

/-- Uniform asymptotics on admissible runs of fixed parity. -/
def OnRuns (J : Finset Line) (β : ℝ) (e : ℕ) (f : ℕ → ℝ) (b : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop, ∀ {N l}, Run J β N H l e →
    |(∑ i ∈ range H, f (step e l i)) - H*b| ≤ H*δ

lemma sum_error {V : Type} [NormedAddCommGroup V] {f : V → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {x y : ℕ → V} {H : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hx : ∑ i ∈ range H, ‖x i - y i‖^2 ≤ H*δ^2) :
    |(∑ i ∈ range H, f (x i)) - ∑ i ∈ range H, f (y i)| ≤ H*(K*δ) := by
  have he := sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℝ)) (fun i => ‖x i-y i‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at he
  have hh : (∑ i ∈ range H, ‖x i-y i‖) ≤ H * δ := by
    apply le_of_sq_le_sq _ (by positivity)
    exact he.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring))
  rw [← sum_sub_distrib,mul_left_comm (H:ℝ)]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ K))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (Real.norm_eq_abs _).symm.le.trans (hf.norm_sub_le _ _)

namespace Arena

variable {A : Arena} {J : Finset Line} {E : Curve}
  {e : ℕ} {β : ℝ} {K : ℝ≥0} {B : ℝ} {f : A.Vectors J → ℝ}

theorem model_integrals (Γ : A.Rims (leftEdge β)) (h : MassInv E) (r : WindowRate β)
    (e : ℕ) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ B) :
    Tendsto (fun k => ∫ z, f (A.preview E J e k z) ∂law) atTop
      (𝓝 (∫ z, f (A.model E J e z) ∂law)) := by
  have hs := r.edge_lo.trans_lt Γ.margin
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun k => (hf.comp (A.preview_dep E J e k).cont).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => hb _)
  exact (regular_full Γ h (by linarith) J e).mono fun _ hz =>
    hf.continuousAt.tendsto.comp (preview_limit Γ hs hz)

end Arena

end Degree
