import Degree.SmallIntervals

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- A single absolute error for all radii and all admissible lengths. -/
def UniformLaw (β : ℝ) (e : ℕ) (P : ℝ → ℕ → Prop) (F : ℝ → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ H, Length β N H →
    ∀ t : ℝ, |fraction e P N H t - F t| < δ

variable {P : ℝ → ℕ → Prop} {F : ℝ → ℝ} {β : ℝ} {e : ℕ}

lemma total_parity (r : WindowRate β) (he : e < 2) :
    WindowLimit β e (fun _ => True) (1/2) := by
  refine exact_windows (J:=∅) r he ⟨zero_le_one,le_rfl⟩ ?_
  intro δ hd
  exact Eventually.of_forall (fun H _ _ _ => by simp;positivity)

lemma hits_mono {p q : ℕ → Prop} (h : ∀ i, p i → q i) (e N H : ℕ) :
    hits e p N H ≤ hits e q N H := by
  apply card_le_card
  intro i hi
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h1,h2,h _ h3⟩

lemma law_all (h : Profile F) (hp : Monotone P)
    (ht : ∀ x, WindowLimit β e (P x) (F x)) (r : WindowRate β) (he : e < 2) :
    UniformLaw β e P F := by
  intro δ hd
  have hh := half_pos hd
  obtain ⟨R,hR,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((Metric.tendsto_nhds.mp h.full) _ hh)).exists
  rw [Real.dist_eq,abs_lt] at hb
  filter_upwards [uniform_compact h hp ht hh R, total_parity r he _ hh] with N hN hn
  intro H hH t
  have ha := hN H hH
  have hm := fraction_mono hp e N H
  rcases le_or_gt t 0 with ht|ht
  · have hz := ha 0 ⟨le_rfl,hR⟩
    rw [h.zero _ ht]
    rw [h.zero _ le_rfl] at hz
    have hg : 0 ≤ fraction e P N H t := by unfold fraction;positivity
    rw [abs_lt] at hz ⊢
    constructor <;> linarith [hm ht]
  rcases le_or_gt t R with hu|hu
  · exact (ha t ⟨ht.le,hu⟩).trans (half_lt_self hd)
  have h1 := abs_lt.mp (ha R ⟨hR,le_rfl⟩)
  have h2 := abs_lt.mp (hn H hH)
  have ht' : fraction e P N H t ≤ (hits e (fun _ => True) N H:ℝ)/H := by
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (hits_mono (fun _ _ => trivial) _ _ _)) (by positivity)
  rw [abs_lt]
  constructor <;> linarith [hm hu.le,h.half t,h.mono hu.le]

lemma UniformLaw.at_radius (h : UniformLaw β e P F) (t : ℝ) :
    WindowLimit β e (P t) (F t) :=
  fun _ hd => (h _ hd).mono fun _ hN H hH => hN H hH t

end Degree
