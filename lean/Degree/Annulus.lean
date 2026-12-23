import Degree.RealShift

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {P Q S : ℕ → Prop} {β x y : ℝ} {e : ℕ}

lemma insert_hits {N H : ℕ} (e : ℕ) (h : ∀ n ≥ N, S n → Q n ∧ ¬ P n)
    (hp : ∀ n, P n → Q n) :
    hits e P N H + hits e S N H ≤ hits e Q N H := by
  unfold hits
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro n hn
    rcases mem_union.mp hn with h1|h2
    · obtain ⟨ha,hb,hc⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨ha,hb,hp _ hc⟩
    · obtain ⟨ha,hb,hc⟩ := mem_filter.mp h2
      exact mem_filter.mpr ⟨ha,hb,(h _ (mem_Ico.mp ha).1 hc).1⟩
  · apply disjoint_left.mpr
    intro n hn hn'
    obtain ⟨ha,_,hc⟩ := mem_filter.mp hn'
    exact (h _ (mem_Ico.mp ha).1 hc).2 (mem_filter.mp hn).2.2

theorem shell (r : WindowRate β) (hP : WindowLimit β e P x) (hQ : WindowLimit β e Q y)
    (h : ∀ᶠ n : ℕ in atTop, S n → Q n ∧ ¬ P n) (hp : ∀ n, P n → Q n)
    (hf : Frequent β e S) : x < y := by
  obtain ⟨c,hc,ht⟩ := hf
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  have hd : 0 < c/2 := half_pos hc
  obtain ⟨N,⟨h0,h1⟩,h2,h3⟩ := (((eventually_gt_atTop a).and ht).and
    ((hP _ hd).and (hQ _ hd))).exists
  have hh := r.full (Nat.zero_le a |>.trans_lt h0)
  have hn := hh.pos (Nat.zero_le a |>.trans_lt h0)
  have ht' := insert_hits (N:=N) (H:=N) e (fun n hn' => ha _ (h0.le.trans hn')) hp
  have hw : (hits e P N N:ℝ)/N + c ≤ (hits e Q N N:ℝ)/N := by
    rw [le_div_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',mul_comm c]
    exact (add_le_add le_rfl (h1 _ hh)).trans (by exact_mod_cast ht')
  linarith [(abs_lt.mp (h2 _ hh)).1,(abs_lt.mp (h3 _ hh)).2]

namespace Prescription
open Arena

variable {K : Panel} {J : Finset Line} {T : Finset ℝ} {R : ℕ}
  {E : Curve} {e n : ℕ} {β ε : ℝ} (Y : Prescription K J T R)

lemma strict {D : ℕ → ℂ → ℂ} {d : ℤ} {F : ℝ → ℝ}
    (r : WindowRate β) (h : UniformLaw β e (Y.success D d) F)
    (hr : ∀ᶠ n : ℕ in atTop, ∀ j : J, DifferentiableOn ℂ (D (j.val.index n)) (half (1/2))
      ∧ RealGerm (D (j.val.index n)))
    (hf : ∀ W : Prescription K J T R, ∀ t > 0, Frequent β e (W.success D d t)) :
    StrictMonoOn F (Set.Ici 0) := by
  intro a ha b _ hab
  let t := (a+b)/2
  let δ := (b-a)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hab)
  have ht : 0 ≤ t := by unfold t;rw [Set.mem_Ici] at ha;linarith
  refine shell r (h.at_radius a) (h.at_radius b) ?_ (fun n => Y.success_mono D d hab.le n)
    (hf (Y.move t) _ hd)
  exact hr.mono (fun _ hn => Y.shifted_bracket hn ht hd
    (by unfold t δ;linarith) (by unfold t δ;linarith))

end Prescription

end Degree
