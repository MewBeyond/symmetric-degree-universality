import Degree.Cylinder

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory
namespace Random

scoped instance dialMeasurable : MeasurableSpace Dials := borel _
scoped instance dialBorel : BorelSpace Dials := ⟨rfl⟩

def allDials : TopologicalSpace.PositiveCompacts Dials :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

/-- Normalized Haar measure on the countable product. -/
def law : Measure Dials := Measure.haarMeasure allDials

scoped instance prob : IsProbabilityMeasure law := ⟨Measure.haarMeasure_self (K₀:=allDials)⟩
scoped instance groupLaw : law.IsHaarMeasure := by unfold law;infer_instance

lemma int {f : Dials → ℝ} (h : Continuous f) : Integrable f law :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma constant (c : ℝ) : (∫ _ : Dials, c ∂law) = c := by
  rw [integral_const,measureReal_univ_eq_one,one_smul]

variable {E : Curve} {P : Finset ℕ} {f : Dials → ℝ} {δ : ℝ}

lemma visits_cont (E : Curve) (hf : Continuous f) (H : ℕ) :
    Continuous (fun z => visits E H z f) :=
  continuous_finset_sum _ fun _ _ => hf.comp (continuous_const.mul continuous_id)

lemma visits_mean (E : Curve) (hf : Continuous f) (H : ℕ) :
    (∫ z, visits E H z f ∂law) = H * ∫ z, f z ∂law := by
  unfold visits
  rw [integral_finset_sum]
  · simp only [integral_mul_left_eq_self,sum_const,card_range,nsmul_eq_mul]
  · exact fun _ _ => int (hf.comp (continuous_const.mul continuous_id))

lemma cylinder_weyl (hf : Depends P f) (hp : ∀ p ∈ P, E.Ord p) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ x, |visits E H x f - H * (∫ z, f z ∂law)| ≤ H*δ := by
  filter_upwards [hf.stable hp hd] with H hh
  intro x
  have he := norm_integral_le_of_norm_le_const (μ:=law)
    (f:=fun z => visits E H x f - visits E H z f) (C:=H*δ)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs];exact hh x z)
  rwa [integral_sub (integrable_const _) (int (visits_cont E hf.cont H)),constant,
    visits_mean E hf.cont,measureReal_univ_eq_one,mul_one,Real.norm_eq_abs] at he

lemma mesh_bound {ι : Type} [Fintype ι] {w : ι → ℝ} {B : ℝ}
    (hf : Continuous f) (hm : ∑ i, w i = 1) (y : ι → Dials)
    (h : ∀ z, ∑ i, w i * f (y i * z) ≤ B) :
    (∫ z, f z ∂law) ≤ B := by
  have hi (i : ι) : Integrable (fun z => w i * f (y i * z)) law :=
    (int (hf.comp (continuous_const.mul continuous_id))).const_mul _
  have hh := integral_mono (integrable_finset_sum _ (fun i _ => hi i))
    (integrable_const B) h
  rw [integral_finset_sum _ (fun i _ => hi i),constant] at hh
  simpa only [integral_const_mul,integral_mul_left_eq_self,← sum_mul,hm,one_mul] using hh

lemma cs (hf : Continuous f) : (∫ z, f z ∂law)^2 ≤ ∫ z, f z ^ 2 ∂law := by
  let b := ∫ z, f z ∂law
  have hn := integral_nonneg (μ:=law) (f:=fun z => f z^2-(2*b*f z-b^2))
    (fun z => by change 0 ≤ f z^2-(2*b*f z-b^2);nlinarith [sq_nonneg (f z-b)])
  dsimp only at hn
  rw [integral_sub (int (hf.pow 2)) (int ((continuous_const.mul hf).sub continuous_const)),
    integral_sub ((int hf).const_mul _) (integrable_const _),constant,integral_const_mul] at hn
  unfold b at hn
  linarith

end Random

end Degree
