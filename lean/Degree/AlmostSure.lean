import Degree.IntegrableBlocks

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Random

variable {V : Type} [NormedAddCommGroup V] {f : ℕ → Dials → V}

lemma ae_series (hc : ∀ k, Continuous (f k))
    (h : Summable fun k => ∫ z, ‖f k z‖ ∂law) :
    ∀ᵐ z ∂law, Summable fun k => ‖f k z‖ := by
  let g := fun k z => ENNReal.ofReal ‖f k z‖
  have hg (k) : AEMeasurable (g k) law :=
    ((hc k).norm.measurable.ennreal_ofReal).aemeasurable
  have ht : (∫⁻ z, ∑' k, g k z ∂law) ≠ ⊤ := by
    rw [lintegral_tsum hg]
    have he (k) : (∫⁻ z, g k z ∂law) = ENNReal.ofReal (∫ z, ‖f k z‖ ∂law) :=
      (ofReal_integral_eq_lintegral_ofReal (int (hc k).norm) (ae_of_all _ fun z =>
        norm_nonneg (f k z))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (fun z =>
      norm_nonneg (f k z))) h]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hg) ht] with z hz
  change Summable fun k => (‖f k z‖₊:ℝ)
  rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
  simpa only [g,ofReal_norm_eq_enorm,enorm_eq_nnnorm] using hz.ne

lemma series_set (hc : ∀ k, Continuous (f k)) :
    MeasurableSet {z | Summable fun k => ‖f k z‖} := by
  have ht (n : ℕ) : Measurable fun z => ∑ k ∈ range n, ‖f k z‖ :=
    (continuous_finset_sum _ fun k _ => (hc k).norm).measurable
  have he (z : Dials) : (Summable fun k => ‖f k z‖) ↔
      ∃ c, Tendsto (fun n => ∑ k ∈ range n, ‖f k z‖) atTop (𝓝 c) :=
    exists_congr fun _ => hasSum_iff_tendsto_nat_of_nonneg (fun k => norm_nonneg (f k z)) _
  simp_rw [he]
  exact measurableSet_exists_tendsto ht

namespace Arena

def regular (A : Arena) (E : Curve) (J : Finset Line) (e : ℕ) : Set Dials :=
  {z | Summable fun k => ‖A.randomBlock E J e k z‖}

lemma regular_meas (A : Arena) (E : Curve) (J : Finset Line) (e : ℕ) :
    MeasurableSet (A.regular E J e) := series_set (A.block_cont E J e)

theorem regular_full {A : Arena} {E : Curve} {α : ℝ} (Γ : A.Rims α)
    (h : MassInv E) (hs : 3/4 < Γ.σ) (J : Finset Line) (e : ℕ) :
    ∀ᵐ z ∂law, z ∈ A.regular E J e :=
  ae_series (A.block_cont E J e) (random_norm_sum Γ h hs J e)

end Arena

end Degree
