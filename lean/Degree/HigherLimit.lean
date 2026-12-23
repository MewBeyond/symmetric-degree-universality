import Degree.Domination

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def costRatio (E : Curve) (u : Pair) :=
  1 + |sin (((u.2+2:ℕ):ℝ) * E.θ u.1)|⁻¹

lemma costRatio_ge (E : Curve) (u : Pair) : 1 ≤ costRatio E u :=
  le_add_of_nonneg_right (by positivity)

lemma cell_crude (E : Curve) (d : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    {s : ℂ} (hs : σ ≤ s.re) (u : Pair) :
    ‖fullCell E d u s - dim d * driftCell E u s‖ ≤ costRatio E u * weakCost σ u := by
  rw [cell_identity,add_sub_cancel_right]
  have hc := costRatio_ge E u
  have hw := weak_nn σ u
  by_cases h : E.Ord u.1
  · have h' : ¬E.SS u.1 := fun ht => h.2 ht.2
    rw [ordCell,if_pos h,oddCell,if_neg (fun hh => h' hh.1),mul_zero,add_zero,
      norm_mul,Complex.norm_real,norm_eq_abs]
    exact mul_le_mul
      ((charE_inv (h.harmonic (show 0 < u.2+2 by omega)).1 d).trans
        (le_add_of_nonneg_left one_pos.le))
      ((logCell_cost _ _).trans (atom_weak h.1.1.two_le hσ hs _))
      (norm_nonneg _) (one_pos.le.trans hc)
  · rw [ordCell,if_neg h,zero_add,norm_mul,norm_pow,norm_neg,norm_one,
      one_pow,one_mul]
    exact (odd_cost _ hσ hs u).trans (le_mul_of_one_le_left hw hc)

lemma higher_tiny (E : Curve) {σ ε : ℝ}
    (hσ : 1/2 < σ) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ s : ℂ, σ ≤ s.re →
      ‖(∑' u, fullCell E d u s) / dim d - drift E s‖ < ε := by
  have ha (u : Pair) : 0 ≤ costRatio E u * weakCost σ u :=
    mul_nonneg (one_pos.le.trans (costRatio_ge _ _)) (weak_nn _ _)
  have hb (u : Pair) : 0 ≤ 2 * weakCost σ u := mul_nonneg (by norm_num) (weak_nn _ _)
  filter_upwards [tannery ha hb ((weak_sum hσ).mul_left 2) he] with d hd
  intro s hs
  have h0 : 0 ≤ σ := by linarith
  have h1 := (full_normal E d).sum (hσ.trans_le hs)
  have h2 := (drift_normal E).sum (hσ.trans_le hs)
  rw [drift,← tsum_div_const,← (h1.div_const (dim d:ℂ)).tsum_sub h2]
  apply hd
  · intro u
    have hne : (dim d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dim_pos d).ne'
    rw [div_sub' hne,norm_over]
    exact div_le_div_of_nonneg_right (cell_crude _ _ h0 hs _) (dim_pos _).le
  · intro u
    refine (norm_sub_le _ _).trans ?_
    rw [norm_over,two_mul]
    apply add_le_add _ (drift_cost _ h0 hs _)
    rw [div_le_iff₀ (dim_pos _),mul_comm]
    exact full_cost _ _ h0 hs _

end Degree
