import Degree.SingleDial

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena
open Random

variable {A : Arena} {E : Curve} {J : Finset Line} {α : ℝ} {e p : ℕ}
  {z : Dials} {t : ℝ}

theorem lower_change (ho : E.Ord p) (hz : z ∈ A.regular E J e)
    (hr : adjust p t * z ∈ A.regular E J e) :
    (∑' k, A.randomBlock E J e k (adjust p t * z)) - ∑' k, A.randomBlock E J e k z =
    A.beam E J e p (Circle.exp t * z p) - A.beam E J e p (z p) := by
  have h : Summable fun k => A.randomBlock E J e k (adjust p t * z) :=
    Summable.of_norm hr
  have h' : Summable fun k => A.randomBlock E J e k z := Summable.of_norm hz
  refine tendsto_nhds_unique (h.hasSum.tendsto_sum_nat.sub h'.hasSum.tendsto_sum_nat)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop p] with k hk
  have hc : p < 2^k := hk.trans_lt Nat.lt_two_pow_self
  rw [block_prefix,block_prefix,middle,middle,← sum_sub_distrib,sum_eq_single_of_mem p
    (band_mem.mpr ⟨⟨Nat.zero_le _,by unfold limitAt; omega⟩,ho⟩),cutoff_one hc.le]
  · simp [adjust]
  · intro q _ hq
    simp [adjust,hq]

lemma model_change (Γ : A.Rims α) (hs : 5/6 < Γ.σ)
    (ho : E.Ord p) (hz : z ∈ A.regular E J e)
    (hr : adjust p t * z ∈ A.regular E J e) :
    ‖(A.model E J e (adjust p t * z) - A.model E J e z) -
      (A.beam E J e p (Circle.exp t * z p) - A.beam E J e p (z p))‖ ≤
    |t| * penalty Γ J p := by
  rw [← lower_change ho hz hr,model,model,
    add_sub_add_comm,add_sub_cancel_right,add_sub_add_left_eq_sub]
  exact higher_change Γ hs J e z ho t

end Arena

end Degree
