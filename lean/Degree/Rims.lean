import Degree.Shrink

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real Metric
namespace Arena

variable {A : Arena} {α : ℝ}

/-- Finite circles controlling the entire compact and the boundary slots. -/
structure Rims (A : Arena) (α : ℝ) where
  σ : ℝ
  R : ℝ
  margin : α < σ
  positive : 0 < R
  r : ℝ
  radius : 0 < r
  centers : Finset ℂ
  contain : ∀ c ∈ centers, ∀ z ∈ closedBall c r, σ ≤ z.re ∧ ‖z‖ ≤ R
  C : ℝ
  pos : 0 < C
  control : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (half α) →
    ‖A.read g‖^2 ≤ C * ∑ c ∈ centers, rim c r g

lemma read_sq {g : ℂ → ℂ} (h : A.visible g) {B : ℝ} (hn : 0 ≤ B)
    (hb : ∀ z ∈ A.region, ∀ k ≤ A.order, ‖iteratedDeriv k g z‖^2 ≤ B) :
    ‖A.read g‖^2 ≤ B := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_sqrt hn).le
  rw [Prod.norm_def]
  refine max_le ((ContinuousMap.norm_le _ (sqrt_nonneg _)).mpr (fun s => ?_))
    ((pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr (fun i => ?_))
  · rw [read,Panel.view_at h.1.continuousOn]
    apply le_sqrt_of_sq_le
    simpa using hb _ (Or.inl s.property) 0 (Nat.zero_le _)
  · exact le_sqrt_of_sq_le (hb _ (Or.inr ⟨i.1.val,i.1.property,rfl⟩)
      i.2.val (Nat.le_of_lt_succ i.2.isLt))

theorem rims_exist (h : α < A.K.lo) : Nonempty (A.Rims α) := by
  obtain ⟨σ,R,hσ,hr,hb⟩ := compact_margin A.compact (inside h)
  let r := (σ-α)/2
  have hp : 0 < r := half_pos (sub_pos.mpr hσ)
  obtain ⟨d,C,hd,_,hc,he⟩ := shrink_all hp A.order
  obtain ⟨t,ht,ht'⟩ := A.compact.elim_nhds_subcover (fun c => closedBall c d)
    (fun _ _ => closedBall_mem_nhds _ hd)
  have hv (c : ℂ) (hct : c ∈ t) (z : ℂ) (hz : z ∈ closedBall c r) :
      σ-r ≤ z.re ∧ ‖z‖ ≤ R+r := by
    have ha := hb _ (ht _ hct)
    have hh : ‖c-z‖ ≤ r := by rw [← dist_eq_norm,dist_comm];exact mem_closedBall.mp hz
    have hs := Complex.re_le_norm (c-z)
    rw [Complex.sub_re] at hs
    exact ⟨by linarith [ha.1],(norm_le_norm_add_norm_sub c z).trans
      (add_le_add ha.2 hh)⟩
  have h0 : α < σ-r := by unfold r; linarith
  refine ⟨⟨σ-r,R+r,h0,by positivity,r,hp,t,hv,C,hc,fun g hg => ?_⟩⟩
  have hn := sum_nonneg (s:=t) (fun c _ => rim_nn c r g)
  refine read_sq (seen h hg) (mul_nonneg hc.le hn) ?_
  intro z hz k hk
  obtain ⟨c,hc',hz'⟩ := Set.mem_iUnion₂.mp (ht' hz)
  have ha := (hg.analyticOnNhd (open_half _)).mono
    (show closedBall c r ⊆ half α from fun w hw => h0.trans_le (hv _ hc' w hw).1)
  exact (he g c ha z hz' k hk).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (fun c _ => rim_nn c r g) hc') hc.le)

end Arena

end Degree
