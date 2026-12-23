import Degree.FullLaw

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {P : ℕ → Prop} {β b : ℝ} {e : ℕ}

lemma WindowLimit.least (h : WindowLimit β e P b) (r : WindowRate β) :
    Tendsto (leastRatio β e P) atTop (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [h _ (half_pos hd),eventually_gt_atTop (0:ℕ)] with N hN h₀
  let u : {H // Length β N H} := ⟨N,r.full h₀⟩
  haveI : Nonempty {H // Length β N H} := ⟨u⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_le.mpr ?_) (half_lt_self hd)
  constructor
  · rw [le_sub_iff_add_le]
    apply le_ciInf
    intro i
    exact (lt_sub_iff_add_lt.mp (abs_lt.mp (hN i.val i.property)).1).le
  · rw [sub_le_iff_le_add]
    apply le_trans (ciInf_le ?_ u)
    · exact (sub_lt_iff_lt_add.mp (abs_lt.mp (hN N u.property)).2).le
    · refine ⟨0,?_⟩
      rintro _ ⟨i,rfl⟩
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem FullLaw.quantile {U : ℝ → ℕ → Prop} {F : ℝ → ℝ}
    (h : FullLaw β e U F) (hb : b ∈ Set.Ioo (0:ℝ) (1/2)) :
    ∃! t : ℝ, 0 < t ∧ F t = b := by
  obtain ⟨R,hR,hr⟩ := ((eventually_ge_atTop (0:ℝ)).and (h.full.eventually
    (lt_mem_nhds hb.2))).exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hR h.cont.continuousOn
    (show b ∈ Set.Icc (F 0) (F R) from ⟨by rw [h.zero 0 le_rfl];exact hb.1.le,hr.le⟩)
  have ht' : 0 < t := by
    by_contra! hn
    rw [h.zero _ hn] at he
    exact hb.1.ne he
  exact ⟨t,⟨ht',he⟩,fun y hy => h.strict.injOn hy.1.le ht.1 (hy.2.trans he.symm)⟩

theorem FullLaw.bracket {U : ℝ → ℕ → Prop} {F : ℝ → ℝ} {t δ : ℝ}
    (h : FullLaw β e U F) (ht : 0 < t) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ H, Length β N H →
      fraction e U N H (t-δ) < F t ∧ F t < fraction e U N H (t+δ) := by
  have hl : F (t-δ) < F t := by
    rcases le_total (t-δ) 0 with he|he
    · rw [h.zero _ he]
      exact (h.range ht).1
    exact h.strict he ht.le (by linarith)
  have hu := h.strict (Set.mem_Ici.mpr ht.le)
    (Set.mem_Ici.mpr (by linarith : 0 ≤ t+δ)) (by linarith)
  filter_upwards [h.uniform _ (sub_pos.mpr hl),h.uniform _ (sub_pos.mpr hu)] with N ha hb
  intro H hH
  constructor <;> linarith [(abs_lt.mp (ha H hH (t-δ))).2,(abs_lt.mp (hb H hH (t+δ))).1]

end Degree
