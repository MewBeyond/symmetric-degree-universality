import Degree.Oscillate

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Rotation

variable {P : Type} [Fintype P] {a : Board P} {δ : ℝ}

omit [Fintype P] in
lemma path_error {f g : C(Board P,ℂ)} (h : ∀ z, ‖f z-g z‖ < δ) (H : ℕ) (x : Board P) :
    ‖pathSum a f H x - pathSum a g H x‖ ≤ H * δ := by
  rw [pathSum,pathSum,← sum_sub_distrib]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    norm_sum_le_of_le (range H) (fun i _ => (h (a^i*x)).le)

theorem translation (h : free a) (f : C(Board P,ℂ)) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ x y, ‖pathSum a f H x - pathSum a f H y‖ ≤ H*δ := by
  obtain ⟨g,hg,he⟩ := approx f (show 0 < δ/3 by positivity)
  obtain ⟨B,hB⟩ := oscillation h hg
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (B/(δ/3)))] with H hH
  intro x y
  have hx := path_error (a:=a) he H x
  have hy := path_error (a:=a) he H y
  have hk := (div_le_iff₀ (by positivity : 0 < δ/3)).mp hH
  rw [norm_sub_rev] at hy
  apply (norm_sub_le_norm_sub_add_norm_sub _ (pathSum a g H x) _).trans
  have hr := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hB H x y) hy)
  linarith

def count (a : Board P) (f : Board P → ℝ) (H : ℕ) (x : Board P) :=
  ∑ i ∈ range H, f (a^i * x)

lemma translated_count (h : free a) {f : Board P → ℝ} (hf : Continuous f) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ x y, |count a f H x - count a f H y| ≤ H*δ := by
  let g : C(Board P,ℂ) := ⟨_,Complex.continuous_ofReal.comp hf⟩
  have he (H : ℕ) (x : Board P) : pathSum a g H x = (count a f H x : ℂ) := by
    rw [count,Complex.ofReal_sum]
    rfl
  filter_upwards [translation h g hd] with H ht
  intro x y
  simpa only [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using ht x y

end Rotation

end Degree
