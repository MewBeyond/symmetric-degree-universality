import Degree.Peak

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Boundary

lemma backing (z : ℂ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (conj z = z → conj w = w) ∧ (w*z).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1,by simp,by simp,by simp [h]⟩
  have hv := norm_pos_iff.mpr h
  refine ⟨conj z / (‖z‖:ℂ),?_,?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hv.le,div_self hv.ne']
  · intro hc
    simp [hc]
  · rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_div,Complex.ofReal_re,pow_two,mul_div_cancel_right₀ _ hv.ne']

lemma orient (t : ℝ) (w : ℂ) (hw : ‖w‖ = 1) (hr : t = 0 → conj w = w) :
    ∃ u : Direction, ∀ p, u.projection p = |(w*oscillate t p).re| := by
  rcases le_or_gt 0 t with h|h
  · exact ⟨⟨t,w,h,hw,hr⟩,fun _ => rfl⟩
  · refine ⟨⟨-t,conj w,by linarith,by simpa using hw,fun ht => by linarith⟩,fun p => ?_⟩
    change |(conj w * oscillate (-t) p).re| = _
    have hh : oscillate (-t) p = conj (oscillate t p) := by
      rw [oscillate,oscillate,← atom_conj]
      simp
    rw [hh,← map_mul,Complex.conj_re]

lemma atom_cartesian (p : ℕ) (s : ℂ) :
    atom p s = ((Real.exp (-(Real.log p)*s.re)):ℂ) * oscillate s.im p := by
  rw [show atom p s = atom p (s.re + s.im*Complex.I) by rw [Complex.re_add_im],
    atom_add,Complex.ofReal_exp]
  simp [atom,oscillate]

lemma scalar_amplitude (s : ℂ) (w : ℂ) (p n : ℕ) :
    |(w * (((-Real.log p:ℝ):ℂ)^n * atom p s)).re| =
    |Real.log p|^n * Real.exp (-Real.log p*s.re) * |(w * oscillate s.im p).re| := by
  rw [atom_cartesian,show w * (((-Real.log p:ℝ):ℂ)^n *
       ((Real.exp (-(Real.log p)*s.re):ℂ) * oscillate s.im p)) =
       (((-Real.log p)^n * Real.exp (-(Real.log p)*s.re):ℝ):ℂ) *
       (w*oscillate s.im p) by push_cast; ring]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul,abs_mul,abs_pow,abs_neg,abs_of_pos (Real.exp_pos _)]

end Boundary

end Degree
