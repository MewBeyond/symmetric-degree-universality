import Degree.Distribution

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {P : ℝ → ℕ → Prop} {F : ℝ → ℝ} {β δ : ℝ} {e : ℕ}

def fraction (e : ℕ) (P : ℝ → ℕ → Prop) (N H : ℕ) (t : ℝ) :=
  (hits e (P t) N H:ℝ) / H

lemma fraction_mono (hp : Monotone P) (e N H : ℕ) :
    Monotone (fraction e P N H) := by
  intro x y h
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro n hn
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h1,h2,hp h n h3⟩

lemma endpoints (h : Profile F) (hd : 0 < δ) (t : ℝ) :
    ∃ l u, t ∈ Set.Ioo l u ∧ F u - F l < δ := by
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((h.cont.tendsto t).eventually
      (Metric.ball_mem_nhds (F t) (half_pos hd)))
  obtain ⟨a,hl',ha⟩ := exists_between hl
  obtain ⟨b,hb,hb'⟩ := exists_between hu
  refine ⟨a,b,⟨ha,hb⟩,?_⟩
  have hx : F a ∈ Metric.ball (F t) (δ/2) := hlu ⟨hl',ha.trans hu⟩
  have hy : F b ∈ Metric.ball (F t) (δ/2) := hlu ⟨hl.trans hb,hb'⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx hy
  linarith

lemma uniform_compact (h : Profile F) (hp : Monotone P)
    (ht : ∀ x, WindowLimit β e (P x) (F x)) (hd : 0 < δ) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ H, Length β N H → ∀ x ∈ Set.Icc 0 R,
      |fraction e P N H x - F x| < δ := by
  choose l u ho hk using endpoints h (half_pos hd)
  obtain ⟨s,_,hs⟩ := (isCompact_Icc (a:=0) (b:=R)).elim_nhds_subcover
    (fun t => Set.Ioo (l t) (u t)) (fun t _ => isOpen_Ioo.mem_nhds (ho t))
  have hv := (eventually_all_finset s).mpr (fun t _ =>
    (ht (l t) _ (half_pos hd)).and (ht (u t) _ (half_pos hd)))
  filter_upwards [hv] with N hN
  intro H hH x hx
  obtain ⟨t,ht',hm⟩ := Set.mem_iUnion₂.mp (hs hx)
  have ha : |fraction e P N H (l t) - F (l t)| < δ/2 := (hN t ht').1 _ hH
  have hb : |fraction e P N H (u t) - F (u t)| < δ/2 := (hN t ht').2 _ hH
  have hg := fraction_mono hp e N H
  rw [abs_lt] at ha hb ⊢
  constructor <;> linarith [hg hm.1.le,hg hm.2.le,h.mono hm.1.le,h.mono hm.2.le,hk t]

end Degree
