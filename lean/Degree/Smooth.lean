import Degree.Mellin

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Real

lemma dy_slide (k : ℕ) (a : ℝ) :
    dy k (1/2+(logCost k)⁻¹-a) ≤ 2*dy k (1/2-a) := by
  have hu : dy k (logCost k)⁻¹ ≤ 2 := by
    unfold dy
    apply le_trans (b:=(2:ℝ)^(1:ℝ)) _ (by simp)
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    rw [inv_mul_le_iff₀ (lc_pos k),mul_one]
    unfold logCost;linarith
  rw [show 1/2+(logCost k)⁻¹-a = (logCost k)⁻¹+(1/2-a) by ring,← dy_mul]
  exact mul_le_mul_of_nonneg_right hu (dy_pos _ _).le

/-- The full smooth logarithmic coefficients. The contour integrals
on the horizontal edges are disposed of inside the proof tree. -/
theorem smooth_all {E : Curve} {F : Completion} (g : ClassicalData E F)
    (h : P3 F) (m : MellinInput) {R : ℝ} (hR : 0 < R) :
    ∃ C > (0:ℝ), ∀ d : ℕ, 0 < d → ∀ k : ℕ, ∀ s : ℂ, ‖s‖ ≤ R →
      ‖smooth k s (F.coef d)‖ ≤ C * dim d * height d * logCost k * dy k (1/2-s.re) := by
  obtain ⟨A,ha,hA⟩ := strip_bound g h
  obtain ⟨B,hb,hB⟩ := m R hR
  let mass := ∫ t, window t
  have hp : 0 ≤ mass := integral_nonneg fun t => (window_pos t).le
  refine ⟨2*A*B*(1+mass),by positivity,fun d hd k s hs => ?_⟩
  have hu := height_pos d
  have ht := dim_pos d
  let δ := (logCost k)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (lc_pos _)
  have hl : δ ≤ 1 := inv_le_one_of_one_le₀ (lc_ge _)
  let a := (1:ℝ)/2+δ
  obtain ⟨K,hK⟩ := hB k s hs
  let f := fun z => K z * F.euler d z
  let b := A * dim d * height d / δ
  have hn : 0 < b := by unfold b; positivity
  have hF (z : ℂ) (hz : a ≤ z.re) (_ : z.re ≤ 2) : DifferentiableAt ℂ f z :=
    (hK.analytic z).mul ((regular_euler h g hd).differentiableAt ((open_half _).mem_nhds
      (show (1:ℝ)/2 < z.re from lt_of_lt_of_le (lt_add_of_pos_right _ hδ) hz)))
  have lineB (x : ℝ) (hx : x ∈ Set.Icc a 2) (t : ℝ) :
      ‖line f x t‖ ≤ b*B*dy k (x-s.re)*window t := by
    have hw := hA d hd δ hδ hl (x+t*Complex.I) (by simpa [a] using hx.1) (by simpa using hx.2)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_add] at hw
    have hk := hK.decay x ⟨le_trans (le_add_of_nonneg_right hδ.le) hx.1,hx.2⟩ t
    rw [show line f x t = line K x t * F.euler d (x+t*Complex.I) from rfl, norm_mul]
    refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans ?_
    calc
      _ = b*(‖line K x t‖*(1+|t|)^3) := by unfold b;ring
      _ ≤ _ := by simp only [mul_assoc] at hk ⊢;exact mul_le_mul_of_nonneg_left hk hn.le
  have hs' : a ≤ 2 := by unfold a; linarith
  have eq : (∫ t, line f 2 t) = ∫ t, line f a t := by
    apply move_line (C:=b*B*dy k (2-s.re)) hs' hF
    intro x hx t
    exact (lineB x hx t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dy_mono _ (by linarith [hx.2]))
        (by positivity)) (window_pos _).le)
  rw [← hK.transfer (g.unitarity d hd) (g.right d hd),eq]
  refine (line_cost (lineB a ⟨le_rfl,hs'⟩)).trans ?_
  refine le_trans (b:=b*B*(2*dy k (1/2-s.re))*(1+mass)) ?_ (le_of_eq ?_)
  · have hw := dy_pos k (1/2-s.re)
    gcongr
    · exact dy_slide k s.re
    · exact le_add_of_nonneg_left zero_le_one
  · unfold b δ
    rw [div_inv_eq_mul]
    ring

end Degree
