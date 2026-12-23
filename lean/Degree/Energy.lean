import Degree.Rims

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real MeasureTheory Metric
namespace Arena.Rims

variable {A : Arena} {α : ℝ} (Γ : A.Rims α) {ι : Type}

def cost := Γ.C * (Γ.centers.card+1) * (2*π)

lemma cost_pos : 0 < Γ.cost := by
  have := Γ.pos
  unfold cost
  positivity

lemma rim_expect {t : Finset ι} {w : ι → ℝ} {f : ι → ℂ → ℂ} {B : ℝ}
    (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) (half α))
    (hb : ∀ z : ℂ, Γ.σ ≤ z.re → ‖z‖ ≤ Γ.R → ∑ i ∈ t, w i * ‖f i z‖^2 ≤ B)
    {c : ℂ} (hc : c ∈ Γ.centers) : ∑ i ∈ t, w i * rim c Γ.r (f i) ≤ 2*π * B := by
  let u := fun (i : ι) (x : ℝ) => w i * ‖f i (circleMap c Γ.r x)‖^2
  have hi : ∀ i ∈ t, IntervalIntegrable (u i) volume 0 (2*π) := by
    intro i h
    apply IntervalIntegrable.const_mul
    apply rim_int Γ.radius
    exact (hf i h).continuousOn.mono fun z hz =>
      Γ.margin.trans_le (Γ.contain c hc z (sphere_subset_closedBall hz)).1
  have is : IntervalIntegrable (fun x => ∑ i ∈ t, u i x) volume 0 (2*π) := by
    convert IntervalIntegrable.sum t hi using 1
    ext x
    rw [sum_apply]
  have h := intervalIntegral.integral_mono_on (g:=fun _ => B) (by positivity)
    is (intervalIntegrable_const) (fun x _ => by
      have h' := Γ.contain c hc _ (sphere_subset_closedBall
        (circleMap_mem_sphere c Γ.radius.le x))
      exact hb _ h'.1 h'.2)
  rw [intervalIntegral.integral_finset_sum hi,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul] at h
  simpa only [u,intervalIntegral.integral_const_mul,rim] using h

/-- A scalar mean square controls a joint mean square of suprema and jets. -/
theorem energy {t : Finset ι} {w : ι → ℝ} {f : ι → ℂ → ℂ} {B : ℝ}
    (hn : ∀ i ∈ t, 0 ≤ w i) (hB : 0 ≤ B)
    (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) (half α))
    (hb : ∀ z : ℂ, Γ.σ ≤ z.re → ‖z‖ ≤ Γ.R → ∑ i ∈ t, w i * ‖f i z‖^2 ≤ B) :
    ∑ i ∈ t, w i * ‖A.read (f i)‖^2 ≤ Γ.cost * B := by
  calc
    _ ≤ Γ.C * ∑ i ∈ t, ∑ c ∈ Γ.centers, w i * rim c Γ.r (f i) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (Γ.control _ (hf i hi)) (hn i hi)
    _ ≤ Γ.C * ∑ _c ∈ Γ.centers, 2*π * B := by
      rw [sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ hc => Γ.rim_expect hf hb hc) Γ.pos.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,cost,mul_assoc,mul_assoc,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one (α:=ℝ))) (by positivity)) Γ.pos.le

lemma single {f : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (half α))
    (hb : ∀ z : ℂ, Γ.σ ≤ z.re → ‖z‖ ≤ Γ.R → ‖f z‖ ≤ B) :
    ‖A.read f‖ ≤ √Γ.cost * B := by
  have h := Γ.energy (t:={0}) (w:=fun _ : ℕ => 1) (f:=fun _ => f)
    (by simp) (sq_nonneg B) (fun _ _ => hf)
    (fun z h r => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hb _ h r) 2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt Γ.cost_pos.le]
  simpa using h

end Arena.Rims

end Degree
