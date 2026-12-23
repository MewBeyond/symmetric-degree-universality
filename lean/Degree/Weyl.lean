import Degree.Translation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory
namespace Rotation

variable {P : Type} [Fintype P] {a : Board P} {δ : ℝ}

local instance mBoard (P : Type) : MeasurableSpace (Board P) := borel _
local instance bBoard (P : Type) : BorelSpace (Board P) := ⟨rfl⟩

def whole (P : Type) [Fintype P] : TopologicalSpace.PositiveCompacts (Board P) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def haar (P : Type) [Fintype P] := Measure.haarMeasure (whole P)

local instance haar_prob (P : Type) [Fintype P] : IsProbabilityMeasure (haar P) :=
  ⟨Measure.haarMeasure_self (K₀:=whole P)⟩

local instance haar_group (P : Type) [Fintype P] : (haar P).IsHaarMeasure := by
  unfold haar
  infer_instance

def mean (f : Board P → ℝ) := ∫ z, f z ∂haar P

theorem mean_pos {f : Board P → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    {x : Board P} (hx : 0 < f x) : 0 < mean f :=
  hf.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) hn hx.ne'

omit [Fintype P] in
lemma count_cont (a : Board P) {f : Board P → ℝ} (hf : Continuous f) (H : ℕ) :
    Continuous (count a f H) :=
  continuous_finset_sum _ (fun _ _ => hf.comp (continuous_const.mul continuous_id))

lemma path_mean (a : Board P) {f : Board P → ℝ} (hf : Continuous f) (H : ℕ) :
    mean (count a f H) = H * mean f := by
  unfold mean count
  rw [integral_finset_sum]
  · simp only [integral_mul_left_eq_self,sum_const,card_range,nsmul_eq_mul]
  · intro i _
    exact (hf.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Finite Weyl equidistribution, uniform in the starting point. -/
theorem weyl (h : free a) {f : Board P → ℝ} (hf : Continuous f) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ x, |count a f H x - H * mean f| ≤ H*δ := by
  filter_upwards [translated_count h hf hd] with H ht
  intro x
  have hn := norm_integral_le_of_norm_le_const (μ:=haar P)
    (f:=fun y => count a f H x - count a f H y) (C:=H*δ)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs];exact ht x y)
  rw [integral_sub (integrable_const _) ((count_cont a hf H).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),integral_const,Measure.real,measure_univ,
    ENNReal.toReal_one,one_smul,mul_one,Real.norm_eq_abs] at hn
  rw [← path_mean a hf H]
  exact hn

end Rotation

end Degree
