import Degree.Contour

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-! A scalar smooth Mellin input. It only inverts a single atom. It has
no curve, Dirichlet series, or zero hypothesis among its arguments. -/

open MeasureTheory Real

structure Inverts (k : ℕ) (s : ℂ) (B : ℝ) (K : ℂ → ℂ) : Prop where
  analytic : Differentiable ℂ K
  decay : ∀ x ∈ Set.Icc (1/2:ℝ) 2, ∀ t : ℝ,
    ‖line K x t‖ * (1+|t|)^3 ≤ B * dy k (x-s.re) * window t
  formula : ∀ n : ℕ, (∫ t : ℝ, line K 2 t * ((log n:ℝ) * atom n (2 + t*Complex.I))) =
    weight k n * atom n s

def MellinInput : Prop :=
  ∀ R : ℝ, 0 < R → ∃ B > (0:ℝ), ∀ k : ℕ, ∀ s : ℂ, ‖s‖ ≤ R →
    ∃ K : ℂ → ℂ, Inverts k s B K

def smooth (k : ℕ) (s : ℂ) (u : ℕ → ℂ) :=
  ∑ n ∈ block k, u n * (weight k n * atom n s)

variable {k : ℕ} {s : ℂ} {K : ℂ → ℂ} {B : ℝ}

lemma Inverts.major (h : Inverts k s B K) (t : ℝ) :
    ‖line K 2 t‖ ≤ B * dy k (2-s.re)*window t := by
  refine le_trans (le_mul_of_one_le_right (norm_nonneg _) ?_) (h.decay _ ⟨by norm_num,le_rfl⟩ t)
  exact one_le_pow₀ (by simp)

lemma Inverts.scalar (h : Inverts k s B K) (u : ℕ → ℂ) (n : ℕ) :
    (∫ t, line K 2 t * eTerm u (2+t*Complex.I) n) = u n * (weight k n * atom n s) := by
  rw [← h.formula,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => by unfold eTerm; ring)

theorem Inverts.transfer {d : ℝ} {u : ℕ → ℂ} {D : ℂ → ℂ} (h : Inverts k s B K)
    (hd : ∀ n, ‖u n‖ ≤ d) (he : ∀ z ∈ half 1, HasSum (eTerm u z) (D z)) :
    (∫ t, line (fun z => K z * D z) 2 t) = smooth k s u := by
  let f := fun n (t : ℝ) => line K 2 t * eTerm u (2+t*Complex.I) n
  let g := fun n (t : ℝ) => d * costSeq 2 n * (B * dy k (2-s.re)*window t)
  have hm (n : ℕ) : AEStronglyMeasurable (f n) volume := by
    have hc := h.analytic.continuous
    apply Continuous.aestronglyMeasurable
    unfold f line eTerm atom
    fun_prop
  have hg (n : ℕ) (t : ℝ) : ‖f n t‖ ≤ g n t := by
    dsimp [f,g]
    rw [norm_mul,mul_comm]
    have hv : ‖eTerm u (2+t*Complex.I) n‖ ≤ d * costSeq 2 n := by
      simpa using eTerm_bound (s:=2+t*Complex.I) (hd n)
    exact mul_le_mul hv (h.major t) (norm_nonneg _) ((norm_nonneg _).trans hv)
  have hi : Integrable (fun t => ∑' n, g n t) := by
    unfold g
    simp_rw [tsum_mul_right]
    exact (window_int.const_mul _).const_mul _
  have hl (t : ℝ) : HasSum (fun n => f n t) (line (fun z => K z * D z) 2 t) := by
    simp only [line,f,Complex.ofReal_ofNat]
    apply HasSum.mul_left
    exact he _ (by change (1:ℝ) < (2+t*Complex.I).re; simp)
  have hs := hasSum_integral_of_dominated_convergence (F:=f) g hm
    (fun n => Eventually.of_forall (hg n))
    (Eventually.of_forall fun t => ((cost_sum (show (1:ℝ)<2 by norm_num)).mul_left d).mul_right _)
    hi (Eventually.of_forall hl)
  rw [← hs.tsum_eq]
  unfold f
  simp_rw [h.scalar u]
  refine tsum_eq_sum fun n hn => ?_
  rw [show weight k n = 0 from Classical.byContradiction fun he' => hn (weight_mem he'), Complex.ofReal_zero,zero_mul,mul_zero]

end Degree
