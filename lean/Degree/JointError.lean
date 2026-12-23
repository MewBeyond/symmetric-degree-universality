import Degree.Readings
import Degree.Empirical

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Random
namespace Arena
variable {A : Arena} {E : Curve} {J I : Finset Line} {e : ℕ} {α β ε : ℝ}
  (B : I → A.Channel E J e) {v : A.Vectors I}

def listen := ContinuousLinearMap.pi (fun i => (B i).L)

def deviation (v : A.Vectors I) (x : A.Vectors J) := ‖listen B x - v‖

lemma deviation_lip (v : A.Vectors I) :
    LipschitzWith ‖listen B‖₊ (deviation B v) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq]
  apply (abs_norm_sub_norm_le (listen B x - v) (listen B y - v)).trans
  rw [sub_sub_sub_cancel_right,← map_sub,dist_eq_norm]
  exact (listen B).le_opNorm _

theorem diffuse_tuple (h : ThinSS E) (m : MassInv E) (Γ : A.Rims α)
    (hs : 5/6 < Γ.σ) (hi : I.Nonempty) (hv : ∀ i, A.reflect (v i) = v i) (ε : ℝ) :
    ∀ᵐ z ∂law, deviation B v (A.model E J e z) ≠ ε := by
  have hr := ae_all_iff.mpr (fun i => (B i).diffuse h m Γ hs (hv i) ε)
  filter_upwards [hr] with z hz he
  let y := listen B (A.model E J e z) - v
  obtain ⟨i,_,hh⟩ := univ.exists_max_image (fun i => ‖y i‖)
    (univ_nonempty_iff.mpr hi.to_subtype)
  apply hz i
  have hy : ‖y i‖ = ‖y‖ := (norm_le_pi_norm y i).antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hh j (mem_univ _))
  exact hy.trans he

end Arena

end Degree
