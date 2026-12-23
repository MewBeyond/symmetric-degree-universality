import Degree.Energy
import Degree.ReadSeries
import Degree.CellSeries

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {A : Arena} {β δ : ℝ}

lemma cell_diff (E : Curve) (d : ℕ) (u : Pair) :
    Differentiable ℂ (ordCell E d u) := by
  change Differentiable ℂ (fun s => ordCell E d u s)
  by_cases ho : E.Ord u.1
  · simpa only [ordCell,if_pos ho] using
      ((cell_entire u).const_mul (tailChar E d u : ℂ))
  · simp only [show ordCell E d u = fun _ => 0 by funext z;simp [ordCell,ho]]
    exact differentiable_const _

def high (A : Arena) (E : Curve) (d : ℕ) := A.read (fun s => ∑' u, ordCell E d u s)

lemma high_sum (ha : 5/6 < A.K.lo) (E : Curve) (d : ℕ) :
    HasSum (fun u => A.read (ordCell E d u)) (A.high E d) :=
  read_series ha (ord_normal E d) (fun u => (cell_diff _ _ u).differentiableOn)

lemma high_truncate (Γ : A.Rims β) (ha : 5/6 < A.K.lo) (hs : 5/6 < Γ.σ)
    (hd : 0 < δ) (E : Curve) :
    ∃ U : Finset Pair, ∀ d, ‖A.high E d - ∑ u ∈ U, A.read (ordCell E d u)‖ ≤ δ := by
  have h := (strong_sum hs).mul_left (Real.sqrt Γ.cost)
  obtain ⟨U,hu⟩ := summable_iff_vanishing.mp h _ (gt_mem_nhds hd)
  refine ⟨U, fun d => ?_⟩
  have ht : Tendsto (fun t : Finset Pair => ∑ u ∈ t, A.read (ordCell E d u))
      atTop (𝓝 (A.high E d)) := high_sum ha E d
  apply le_of_tendsto (ht.sub (tendsto_const_nhds
    (x:=∑ u ∈ U, A.read (ordCell E d u)))).norm
  filter_upwards [eventually_ge_atTop U] with t hU
  rw [← sum_sdiff_eq_sub hU]
  apply le_trans (norm_sum_le _ _)
  have hh : ∑ u ∈ t \ U, Real.sqrt Γ.cost * strongCost Γ.σ u < δ :=
    hu _ sdiff_disjoint
  exact (sum_le_sum fun u _ => Γ.single (strong_nn Γ.σ u)
    (cell_diff E d u).differentiableOn (fun _ hz _ => ord_cost E d hs hz u)).trans hh.le

end Arena

end Degree
