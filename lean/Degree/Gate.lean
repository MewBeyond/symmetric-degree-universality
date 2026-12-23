import Degree.JointError

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory
open scoped NNReal
namespace Random

def gate (ε c : ℝ) (n : ℕ) (x : ℝ) := min (max ((n:ℝ)*(ε-x)+c) 0) 1

lemma gate_lip (ε c : ℝ) (n : ℕ) : LipschitzWith (n:ℝ≥0) (gate ε c n) := by
  have hf : LipschitzWith (n:ℝ≥0) (fun x : ℝ => (n:ℝ)*(ε-x)+c) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_right_eq_sub,← mul_sub,sub_sub_sub_cancel_left,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ n),abs_sub_comm,NNReal.coe_natCast]
  exact (hf.max_const 0).min_const 1

lemma gate_range (ε c : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ gate ε c n x ∧ gate ε c n x ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

lemma gate_bound (ε c : ℝ) (n : ℕ) (x : ℝ) : ‖gate ε c n x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (gate_range _ _ _ _).1]
  exact (gate_range _ _ _ _).2

lemma gate_bracket (ε : ℝ) (n : ℕ) (x : ℝ) :
    gate ε 0 n x ≤ (if x < ε then 1 else 0) ∧
      (if x < ε then 1 else 0) ≤ gate ε 1 n x := by
  split
  next h =>
    refine ⟨(gate_range _ _ _ _).2,le_min ?_ le_rfl⟩
    apply le_max_of_le_left
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (by linarith))
  next h =>
    refine ⟨min_le_of_left_le (max_le ?_ le_rfl),(gate_range _ _ _ _).1⟩
    rw [add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

lemma gate_limit {x ε : ℝ} (c : ℝ) (h : x ≠ ε) :
    Tendsto (fun n => gate ε c n x) atTop (𝓝 (if x < ε then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne h with h'|h'
  · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h')).eventually
      (eventually_ge_atTop (1-c))] with n hn
    rw [if_pos h',gate,min_eq_right (le_max_of_le_left (by linarith))]
  · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h')).eventually
      (eventually_ge_atTop c)] with n hn
    rw [if_neg h'.not_gt,gate,max_eq_right (by linarith),min_eq_left zero_le_one]

end Random

open MeasureTheory
namespace Random

variable {ε : ℝ} {f : Dials → ℝ}

lemma probability (hm : AEMeasurable f law) (ε : ℝ) :
    (∫ z, if f z < ε then (1:ℝ) else 0 ∂law) = law.real {z | f z < ε} := by
  let U := {z | hm.mk f z < ε}
  have hu : MeasurableSet U := measurableSet_lt hm.measurable_mk measurable_const
  have he : U =ᵐ[law] {z | f z < ε} := by
    filter_upwards [hm.ae_eq_mk] with z hz
    change (hm.mk f z < ε) = (f z < ε)
    rw [hz]
  rw [measureReal_def,← measure_congr he,← measureReal_def,← integral_indicator_one hu]
  apply integral_congr_ae
  filter_upwards [hm.ae_eq_mk] with z hz
  simp [Set.indicator,U,hz]

lemma speed (hm : AEMeasurable f law) (hn : ∀ᵐ z ∂law, f z ≠ ε) (c : ℝ) :
    Tendsto (fun n => ∫ z, gate ε c n (f z) ∂law) atTop
      (𝓝 (law.real {z | f z < ε})) := by
  rw [← probability hm]
  exact tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (((gate_lip ε c n).continuous.measurable.comp_aemeasurable hm)).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall fun z => gate_bound ε c n (f z))
    (hn.mono fun _ hz => gate_limit c hz)

end Random

end Degree
