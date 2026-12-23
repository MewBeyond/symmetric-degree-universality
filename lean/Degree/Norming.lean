import Degree.Orientation

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

open Boundary
variable {A : Arena}

lemma Sight.emission (f : A.Sight) (w : ℂ) {p : ℕ} (hp : p.Prime) :
    Real.log 2 ^ f.order * (p:ℝ)⁻¹ * |(w*oscillate f.point.im p).re| ≤
      |(w * f.value (A.basisWave p)).re| := by
  rw [f.atom_eq,scalar_amplitude]
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht := Real.log_nonneg (show (1:ℝ) ≤ p by linarith)
  have he : (p:ℝ)⁻¹ ≤ Real.exp (-Real.log p*f.point.re) := by
    have hv := (mul_le_mul_of_nonneg_left f.left ht)
    calc
      _ = Real.exp (-Real.log p) := by
          rw [Real.exp_neg,Real.exp_log (by linarith : (0:ℝ) < p)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg ht]
  have hl := Real.log_le_log (by norm_num) h
  have h0 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  gcongr

theorem norming {v : A.Space} (hr : A.reflect v = v) :
    ∃ (u : Direction) (g : A.Space →L[ℝ] ℝ) (c : ℝ), 0 < c ∧ g v = ‖v‖ ∧
      (∀ x, |g x| ≤ ‖x‖) ∧
      ∀ p : ℕ, p.Prime → c * (p:ℝ)⁻¹ * u.projection p ≤ |g (A.basisWave p)| := by
  obtain ⟨f,hf⟩ := peak v
  obtain ⟨w,hw,hd,hv⟩ := backing (f.value v)
  obtain ⟨u,hu⟩ := orient f.point.im w hw (fun ht => hd (f.real v hr ht))
  let g := Complex.reCLM.comp ((w • f.value).restrictScalars ℝ)
  refine ⟨u,g,Real.log 2 ^ f.order,pow_pos (Real.log_pos (by norm_num)) _,hv.trans hf,?_,?_⟩
  · intro x
    change |(w * f.value x).re| ≤ _
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,hw,one_mul]
    exact f.bound x
  · intro p hp
    rw [hu]
    exact f.emission w hp

end Arena

end Degree
