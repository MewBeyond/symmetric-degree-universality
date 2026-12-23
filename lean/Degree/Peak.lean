import Degree.Sight

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {A : Arena} {E : Curve} {J : Finset Line} {α : ℝ} {e : ℕ} {z : Dials}

lemma peak (v : A.Space) : ∃ f : A.Sight, ‖f.value v‖ = ‖v‖ := by
  by_cases h : ‖v.2‖ ≤ ‖v.1‖
  · have hm : (A.K.lo:ℂ) ∈ A.K.body := by
      rw [A.K.mem]
      simp only [Complex.ofReal_re,Complex.ofReal_im]
      exact ⟨⟨le_rfl,A.K.width.le⟩,neg_nonpos.mpr A.K.tall.le,A.K.tall.le⟩
    have hh : (Set.univ : Set A.K.body).Nonempty := ⟨⟨_,hm⟩,Set.mem_univ _⟩
    obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMaxOn hh v.1.continuous.norm.continuousOn
    refine ⟨A.glass s,((A.glass s).bound v).antisymm ?_⟩
    rw [Prod.norm_def,max_eq_left h]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => hs (Set.mem_univ y)
  · have he : Nonempty A.Tag := by
      by_contra hn
      have hv : v.2 = 0 := funext fun i => (hn ⟨i⟩).elim
      exact h (by rw [hv,norm_zero]; exact norm_nonneg _)
    obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => ‖v.2 i‖) univ_nonempty
    refine ⟨A.gauge i,((A.gauge i).bound v).antisymm ?_⟩
    rw [Prod.norm_def,max_eq_right (le_of_not_ge h)]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y => hi y (mem_univ y)

lemma reflect_sub {v w : A.Space} (h : A.reflect v = v) (g : A.reflect w = w) :
    A.reflect (v-w) = v-w := by
  have hh := reflect_add (v-w) w
  rw [sub_add_cancel,h,g] at hh
  exact (sub_eq_iff_eq_add.mpr hh).symm

lemma preview_aim (h : ThinSS E) (J : Finset Line) (e k : ℕ) (z : Dials) :
    A.admissible (A.preview E J e k z) := by
  intro j
  refine (frame_aim h A.K.low J e _ _ z j).add ?_
  rw [middle,sum_apply]
  apply aim.sum
  intro p _
  exact ((aim_read (A.all_seen (atom_entire p)) (atom_conj p)).real _).real _

theorem model_reflect (h : ThinSS E) (Γ : A.Rims α) (hs : 5/6 < Γ.σ)
    (hz : z ∈ A.regular E J e) (j : J) :
    A.reflect (A.model E J e z j) = A.model E J e z j := by
  have ht := (tendsto_pi_nhds.mp (preview_limit Γ hs hz)) j
  exact tendsto_nhds_unique ((A.reflect_cont.tendsto _).comp ht)
    (ht.congr' (Eventually.of_forall fun k => (preview_aim h J e k z j).2.symm))

end Arena

end Degree
