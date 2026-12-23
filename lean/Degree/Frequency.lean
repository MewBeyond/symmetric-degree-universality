import Degree.Run

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

def hits (e : ℕ) (P : ℕ → Prop) (N H : ℕ) :=
  ((Ico N (N+H)).filter (fun n => n%2 = e ∧ P n)).card

def Length (β : ℝ) (N H : ℕ) := (N:ℝ)^β ≤ H ∧ H ≤ N

/-- A positive lower bound working for every admissible length, eventually. -/
def Frequent (β : ℝ) (e : ℕ) (P : ℕ → Prop) :=
  ∃ c > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ H, Length β N H → H*c ≤ hits e P N H

def leastRatio (β : ℝ) (e : ℕ) (P : ℕ → Prop) (N : ℕ) :=
  ⨅ H : {H // Length β N H}, (hits e P N H.val : ℝ) / H.val

variable {β : ℝ} {e N H : ℕ} {P Q : ℕ → Prop}

lemma Length.pos (h : Length β N H) (hN : 0 < N) : 0 < (H:ℝ) :=
  (Real.rpow_pos_of_pos (by positivity) _).trans_le h.1

lemma WindowRate.full (r : WindowRate β) (hN : 0 < N) : Length β N N := by
  refine ⟨?_,le_rfl⟩
  simpa using Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (N:ℝ) by exact_mod_cast hN) r.le

lemma least_bounds (r : WindowRate β) (e : ℕ) (P : ℕ → Prop) (hN : 0 < N) :
    0 ≤ leastRatio β e P N ∧ leastRatio β e P N ≤ 1 := by
  let H : {H // Length β N H} := ⟨N,r.full hN⟩
  haveI : Nonempty {H // Length β N H} := ⟨H⟩
  constructor
  · exact le_ciInf fun _ => by positivity
  · unfold leastRatio
    apply le_trans (ciInf_le ?_ H)
    · change (hits e P N N : ℝ) / N ≤ 1
      apply (div_le_one (by positivity : (0:ℝ)<N)).mpr
      have hh : hits e P N N ≤ N := by
        unfold hits
        apply le_trans (card_filter_le _ _)
        rw [Nat.card_Ico]
        omega
      exact_mod_cast hh
    · refine ⟨0,?_⟩
      rintro _ ⟨i,rfl⟩
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem Frequent.liminf_pos (h : Frequent β e P) (r : WindowRate β) :
    0 < liminf (leastRatio β e P) atTop := by
  obtain ⟨c,hc,hw⟩ := h
  have ht := (eventually_gt_atTop 0).mono fun _ hn => (least_bounds r e P hn).2
  apply hc.trans_le (le_liminf_of_le (isBoundedUnder_of_eventually_le ht).isCoboundedUnder_ge ?_)
  filter_upwards [hw,eventually_gt_atTop 0] with N hb hn
  haveI : Nonempty {H // Length β N H} := ⟨⟨N,r.full hn⟩⟩
  exact le_ciInf fun i => (le_div_iff₀' (i.property.pos hn)).mpr (hb _ i.property)

theorem Frequent.mono (h : Frequent β e P) (hh : ∀ᶠ n : ℕ in atTop, P n → Q n) :
    Frequent β e Q := by
  obtain ⟨c,hc,hw⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.mp hh
  refine ⟨c,hc,?_⟩
  filter_upwards [hw,eventually_ge_atTop a] with N hb hn
  intro H hH
  apply (hb H hH).trans
  apply Nat.cast_le.mpr
  refine card_le_card (fun n h => ?_)
  obtain ⟨hi,he,hp⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hi,he,ha _ (hn.trans (mem_Ico.mp hi).1) hp⟩

end Degree
