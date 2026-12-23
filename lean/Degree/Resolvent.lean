import Degree.Conductor

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E : Curve} {F : Completion} {d : ℕ}

/-- At the right anchor all real parts have one sign. -/
lemma positive_kernel {ρ : ℂ} (h : ρ.re = 1/2) :
    0 < ((2-ρ)⁻¹).re := by
  rw [Complex.inv_re]
  have hp : 0 < (2-ρ).re := by rw [Complex.sub_re,h];norm_num
  exact div_pos hp (Complex.normSq_pos.mpr
    (norm_pos_iff.mp (hp.trans_le (Complex.re_le_norm _))))

/-- Polynomial height growth is enough for smooth contours. -/
lemma resolvent {ρ z : ℂ} {δ : ℝ} (h : ρ.re = 1/2)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hz : 1/2 + δ ≤ z.re) :
    ‖(z-ρ)⁻¹ - (2-ρ)⁻¹‖ ≤ 6*(1+‖z‖)^2/δ * ((2-ρ)⁻¹).re := by
  have h2 : (2-ρ).re = 3/2 := by rw [Complex.sub_re,h];norm_num
  have h3 : 0 < ‖2-ρ‖ := lt_of_lt_of_le (by rw [h2];norm_num) (Complex.re_le_norm _)
  have hb : δ ≤ ‖z-ρ‖ := le_trans (by rw [Complex.sub_re,h]; linarith) (Complex.re_le_norm _)
  have h1 := hd.trans_le hb
  have hw := norm_nonneg z
  have he : ‖2-z‖ ≤ 2*(1+‖z‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    linarith
  have ht : δ*‖2-ρ‖ ≤ 3*(1+‖z‖)*‖z-ρ‖ := by
    have hu := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub 2 z ρ) hd.le
    nlinarith [mul_le_mul_of_nonneg_right he hd.le,
      mul_le_mul_of_nonneg_left hb hw,mul_nonneg hw h1.le]
  rw [inv_sub_inv (norm_pos_iff.mp h1) (norm_pos_iff.mp h3),sub_sub_sub_cancel_right,
    norm_div,norm_mul,Complex.inv_re,Complex.normSq_eq_norm_sq,h2]
  have hq := mul_le_mul he ht (by positivity) (by positivity)
  field_simp
  nlinarith [show 0 ≤ (1+‖z‖)^2*‖z-ρ‖ by positivity]

lemma P3.away (h : P3 F) (hd : 0 < d) {z : ℂ} (hz : 1/2 < z.re) :
    F.completed d z ≠ 0 := fun e => hz.ne' (h d hd z e)

lemma P3.spectral (h : P3 F) (g : ClassicalData E F) (hd : 0 < d)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (hz : 1/2+δ ≤ z.re) :
    ‖F.ld d z - F.ld d 2‖ ≤ 6*(1+‖z‖)^2/δ * (F.ld d 2).re := by
  let t := fun i => ((2-F.zeros d i)⁻¹).re
  let b := fun i => (z-F.zeros d i)⁻¹ - (2-F.zeros d i)⁻¹
  let A := 6*(1+‖z‖)^2/δ
  have hb : HasSum b (F.ld d z - F.ld d 2) :=
    g.differences d hd z (h.away hd (by linarith))
  have ht : HasSum (fun i => A*t i) (A*(F.ld d 2).re) := (g.real_sum d hd).mul_left _
  have hw (i) : ‖b i‖ ≤ A*t i :=
    resolvent (h d hd _ (g.roots d hd i)) hδ hu hz
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hw ht.summable
  rw [← hb.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hw ht.summable).trans_eq ht.tsum_eq)

end Degree
