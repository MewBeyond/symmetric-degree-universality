import Degree.Radius

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- The full-window limiting mass of an open ball as a function of its
radius. The total mass on one parity is one half. -/
structure Profile (F : ℝ → ℝ) : Prop where
  nn : ∀ t, 0 ≤ F t
  half : ∀ t, F t ≤ 1/2
  zero : ∀ t, t ≤ 0 → F t = 0
  mono : Monotone F
  cont : Continuous F
  full : Tendsto F atTop (𝓝 (1/2))

open MeasureTheory Random
namespace Arena
variable {A : Arena} {E : Curve} {J I : Finset Line} {e : ℕ} {α β ε : ℝ}
  (B : I → A.Channel E J e) {v : A.Vectors I}

theorem profile (h : SmoothPrime E) (C : CM.Points E) (r : WindowRate β)
    (ha : leftEdge β < A.K.lo) (hi : I.Nonempty) (hv : ∀ i, A.reflect (v i) = v i) :
    Profile (fun t => chance B v t / 2) := by
  obtain ⟨Γ⟩ := rims_exist ha
  have hs := r.edge_lo.trans_lt Γ.margin
  have hm := deviation_ae B (h.mass C) Γ hs v
  have hd := diffuse_tuple B h.spike (h.mass C) Γ hs hi hv
  refine ⟨fun _ => div_nonneg measureReal_nonneg (by norm_num),
    fun _ => div_le_div_of_nonneg_right measureReal_le_one (by norm_num),?_,?_,
    (measure_continuous hm hd).div_const _,(measure_all hm).div_const _⟩
  · intro t ht
    have he : {z | deviation B v (A.model E J e z) < t} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ => not_lt_of_ge (ht.trans (norm_nonneg _))
    simp [chance,he]
  · intro s t hst
    exact div_le_div_of_nonneg_right
      (measureReal_mono (fun _ hx => (lt_of_lt_of_le hx hst))) (by norm_num)

end Arena

end Degree
