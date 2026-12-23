import Degree.Resolvent

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
variable {E : Curve} {F : Completion} {d : ℕ}

lemma regular_euler (h : P3 F) (g : ClassicalData E F) (hd : 0 < d) :
    DifferentiableOn ℂ (F.euler d) (half (1/2)) := by
  have he := g.entire d hd
  intro z hz
  change 1/2 < z.re at hz
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.sub
  · apply DifferentiableAt.const_add
    refine DifferentiableAt.fun_sum fun i _ => ?_
    have hs : z + shift d i ∈ half 0 := by
      change 0 < (z + shift d i).re
      rw [Complex.add_re,Complex.natCast_re]
      linarith [Nat.cast_nonneg (α:=ℝ) (shift d i)]
    exact (g.gamma_regular.differentiableAt ((open_half _).mem_nhds hs)).comp z
      (differentiableAt_id.add_const _)
  · exact ((he.differentiableOn.deriv isOpen_univ).differentiableAt (Filter.univ_mem)).div (he z) (h.away hd hz)

lemma spectral_cost (g : ClassicalData E F) :
    ∃ C > (0:ℝ), ∀ d : ℕ, 0 < d → ∀ z : ℂ, 1/2 ≤ z.re →
      ‖F.arch d z‖ + ‖F.ld d 2‖ ≤ C * dim d * height d * (1+‖z‖) := by
  obtain ⟨B,hb,hB⟩ := arch_bound g
  have ha := anchorMass_nonneg
  refine ⟨4*B+anchorMass,by positivity,fun d hd z hz => ?_⟩
  have he := anchor_bound (g.unitarity d hd) (g.right d hd 2 (by
    change (1:ℝ) < (2:ℂ).re;norm_num))
  have ht := hB d hd 2 (by norm_num)
  rw [Complex.norm_ofNat] at ht
  have hm := dim_pos d
  have hn := height_ge d
  have hu : ‖F.ld d 2‖ ≤ B*dim d*height d*(1+2) + dim d*anchorMass := by
    calc
      _ = ‖F.arch d 2 - F.euler d 2‖ := by simp [Completion.euler]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ht he)
  refine (add_le_add (hB _ hd _ hz) hu).trans ?_
  have hx : dim d * anchorMass ≤ dim d * anchorMass * height d :=
    le_mul_of_one_le_right (by positivity) hn
  nlinarith [mul_nonneg (show 0 ≤ (3*B+anchorMass)*dim d*height d by
    have := height_pos d; positivity) (norm_nonneg z)]

/-- The logarithmic derivative estimate used on the whole shifting strip. -/
theorem strip_bound (g : ClassicalData E F) (h : P3 F) :
    ∃ C > (0:ℝ), ∀ d : ℕ, 0 < d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : ℂ,
      1/2+δ ≤ z.re → z.re ≤ 2 →
      ‖F.euler d z‖ ≤ C * dim d * height d / δ * (1+|z.im|)^3 := by
  obtain ⟨B,hb,hB⟩ := spectral_cost g
  refine ⟨189*B, by positivity, fun d hd δ hδ hl z hz hz' => ?_⟩
  have hD := dim_pos d
  have hH := height_pos d
  have hs := h.spectral g hd hδ hl hz
  have hu := hB d hd z (by linarith)
  let b := B * dim d * height d
  let t := 1+‖z‖
  have ht : 1 ≤ t := le_add_of_nonneg_right (norm_nonneg _)
  have hw : t ≤ 3*(1+|z.im|) := by
    have he := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos (by linarith : 0 < z.re)] at he
    unfold t; linarith [abs_nonneg z.im]
  have hh : 0 < b := by unfold b; positivity
  have hb' : (F.ld d 2).re ≤ b*t :=
    (Complex.re_le_norm _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hu)
  calc
    _ ≤ b*t + 6*t^2/δ * (b*t) := by
      refine le_trans ?_ (add_le_add hu (hs.trans (mul_le_mul_of_nonneg_left hb' (by positivity))))
      unfold Completion.euler
      have hv := norm_sub_le_norm_sub_add_norm_sub (F.ld d z) (F.ld d 2) 0
      simp only [sub_zero] at hv
      linarith [norm_sub_le (F.arch d z) (F.ld d z)]
    _ ≤ 7*b/δ*t^3 := by
      have ht0 : 0 < t := by linarith
      field_simp
      nlinarith
    _ ≤ 7*b/δ*(3*(1+|z.im|))^3 := by gcongr
    _ = _ := by unfold b;ring

end Degree
