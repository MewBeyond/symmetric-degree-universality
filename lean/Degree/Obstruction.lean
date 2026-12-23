import Degree.SegmentTest

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def amplitudes (E : Curve) (d b p : ℕ) : ℂ :=
  if E.Ord p then cutoff b p * (charE d (E.θ p) : ℂ) else 0

lemma prefix_expansion (E : Curve) (d b : ℕ) (t : ℝ) :
    expansion (range (limitAt b)) (amplitudes E d b) t =
      prefixSum E d b (slot t) := by
  apply sum_congr rfl
  intro p _
  unfold amplitudes ordWave
  split <;> ring

variable {E : Curve}

lemma prefix_probe (c : MassInv E) (d b : ℕ) (t L : ℝ) :
    ‖expansion (range (limitAt b)) (fun p => amplitudes E d b p * gain p L * gain p L) t‖
      ≤ ∑' p, probeCost E p := by
  refine le_trans ?_ ((probe_sum c).sum_le_tsum
    (range (limitAt b)) (fun p _ => probe_nn _ _))
  refine norm_sum_le_of_le _ fun p _ => ?_
  have hp : 0 ≤ log p := log_natCast_nonneg p
  by_cases h : E.Ord p
  · rw [show amplitudes E d b p * gain p L * gain p L * atom p (slot t) =
        cutoff b p * ordWave E d p (slot t) * gain p L ^ 2 by
          rw [amplitudes,ordWave,if_pos h,if_pos h]; ring,
        norm_mul,norm_mul,Complex.norm_real,norm_of_nonneg (cutoff_nonneg _ _),norm_pow]
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (cutoff_le _ _)).trans
      (ordWave_cost E _ _ (slot_re t).ge))
      (pow_le_pow_left₀ (norm_nonneg _) (gain_bound h.1.1.two_le _) _)
        (sq_nonneg _) (body_nn _ _ _)
  · simpa [amplitudes,h] using probe_nn E p

/-- On each vertical segment of positive length, even some real
constant target has uniform distance at least one from every member. -/
theorem segment_obstruction (h : SmoothPrime E) (c : CM.Points E)
    {a b : ℝ} (hab : a < b) :
    ∃ M : ℝ, ∀ d : ℕ, 0 < d → ∃ t ∈ Set.Icc a b, 1 ≤ ‖center E d (slot t) - M‖ := by
  have hk := isCompact_Icc.image (s:=Set.Icc a b) continuous_slot
  have hu : slot '' Set.Icc a b ⊆ half (5/6) := by
    rintro _ ⟨u,_,rfl⟩
    show 5/6 < (slot u).re
    rw [slot_re]; norm_num
  obtain ⟨B,hB,hb⟩ := compact_error h hk hu
  let L := (b-a)/2
  have hl : 0 < L := by unfold L; linarith
  let C := ∑' p, probeCost E p
  have hc : 0 ≤ C := tsum_nonneg (probe_nn E)
  let M := C/L^2 + B+2
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,fun d hd => ?_⟩
  by_contra! hbad
  obtain ⟨j,hj⟩ := hb d hd
  have hp (u : ℝ) (hu : u ∈ Set.Icc a b) :
      ‖expansion (range (limitAt j)) (amplitudes E d j) u - M‖ ≤ B + 1 := by
    rw [prefix_expansion]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (center E d (slot u)) _).trans
      (add_le_add (by rw [norm_sub_rev];exact hj _ ⟨u,hu,rfl⟩) (hbad _ hu).le)
  have ht (t : ℝ) (h : t ∈ Set.Icc a (a+L)) :=
    expansion_close (t:=t) hl (fun u (hu : u ∈ Set.Icc t (t+L)) =>
      hp u ⟨h.1.trans hu.1,hu.2.trans (by unfold L at *;linarith [h.2])⟩)
  have hs := expansion_close hl ht
  have hm' : ‖L • L • (M:ℂ)‖ ≤ (B+1)*L*L + C := (norm_le_norm_sub_add (L • L • (M:ℂ))
      (expansion (range (limitAt j)) (fun p => amplitudes E d j p * gain p L * gain p L) a)).trans
    (add_le_add (by rw [norm_sub_rev];exact hs) (prefix_probe (h.mass c) d j a L))
  rw [norm_smul,norm_smul,norm_of_nonneg hl.le,Complex.norm_real,norm_of_nonneg hm.le] at hm'
  change L * (L*M) ≤ (B+1)*L*L + C at hm'
  have he : L * (L*M) = C + (B+2)*L^2 := by unfold M; field_simp; ring
  linarith [sq_pos_of_pos hl]

end Degree
