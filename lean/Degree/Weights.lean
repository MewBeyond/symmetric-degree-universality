import Degree.Probe

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {A : Arena}

def slotWeight (L : A.Jets →L[ℂ] ℂ) (i : A.Tag) := L (Pi.single i 1)

lemma slot_sum (L : A.Jets →L[ℂ] ℂ) (v : A.Jets) :
    L v = ∑ i, v i * slotWeight L i := by
  have he : (∑ i, v i • (Pi.single i 1 : A.Jets) : A.Jets) = v := by
    ext j
    simp [sum_apply,Pi.single_apply]
  have := congrArg L he
  rw [map_sum] at this
  simpa only [map_smul,smul_eq_mul,slotWeight] using this.symm

def jetTest (L : A.Jets →L[ℂ] ℂ) (z : ℂ) :=
  L (A.jets (fun s => zLog (s+z)))

lemma highest {L : A.Jets →L[ℂ] ℂ} (i : A.Tag)
    (hh : ∀ j, slotWeight L j ≠ 0 → j.2.val ≤ i.2.val) :
    Tendsto (fun u : ℝ => (u:ℂ)^(i.2.val+1) * jetTest L (approach i.1.val u))
      (𝓝[>] 0) (𝓝 (lead i.2.val * slotWeight L i)) := by
  let F (j : A.Tag) (u : ℝ) :=
    (u:ℂ)^(i.2.val+1) * iteratedDeriv j.2.val zLog (slot j.1.val+approach i.1.val u) *
      slotWeight L j
  let a (j : A.Tag) := if j = i then lead i.2.val * slotWeight L i else 0
  have h (j : A.Tag) : Tendsto (F j) (𝓝[>] 0) (𝓝 (a j)) := by
    by_cases hz : slotWeight L j = 0
    · by_cases he : j = i
      · subst j; simp [F,a,hz]
      · simp [F,a,hz,he]
    have ht := (test_jet (hh j hz) j.1.val i.1.val).mul_const (slotWeight L j)
    by_cases he : j = i
    · subst j; simpa [F,a] using ht
    · have hn : ¬ (j.1.val = i.1.val ∧ j.2.val = i.2.val) :=
        fun h => he (Prod.ext (Subtype.ext h.1) (Fin.ext h.2))
      simpa [F,a,he,hn] using ht
  have hs := tendsto_finset_sum (f:=F) (a:=a) univ (fun j _ => h j)
  rw [Fintype.sum_eq_single i (fun j hj => if_neg hj),if_pos rfl] at hs
  refine hs.congr' (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [jetTest,slot_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold jets F
  rw [iteratedDeriv_comp_add_const,mul_assoc]

lemma eliminate {L : A.Jets →L[ℂ] ℂ} (hq : Quiet (jetTest L)) :
    ∀ v : A.Jets, L v = 0 := by
  have h0 (i : A.Tag) : slotWeight L i = 0 := by
    by_contra hi
    let t := univ.filter (fun j => slotWeight L j ≠ 0)
    have ht : t.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨j,hj,hmax⟩ := t.exists_max_image (fun j => j.2.val) ht
    have hh := highest (L:=L) j (fun k hk => hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩))
    have he := (u_limit.pow j.2.val).mul (hq j.1.val)
    rw [mul_zero] at he
    have hx := tendsto_nhds_unique hh (he.congr' (Eventually.of_forall fun u =>
      show _ = (u:ℂ)^(j.2.val+1) * jetTest L (approach j.1.val u) by rw [pow_succ,mul_assoc]))
    exact mul_ne_zero (lead_ne _) (mem_filter.mp hj).2 hx
  intro v
  simp only [slot_sum L v,h0,mul_zero,sum_const_zero]

end Arena

end Degree
