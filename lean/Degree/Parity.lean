import Degree.Frequency
import Degree.TwoCutoffs

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {J : Finset Line} {β : ℝ} {e H N : ℕ}

/-- First integer of parity e in the translated interval. -/
def origin (e N : ℕ) := (N+1-e)/2

lemma start_step (e N : ℕ) : N ≤ step e (origin e N) 0 := by
  unfold step origin
  omega

lemma fits_step (he : e < 2) {i : ℕ} (hi : i < H/2) :
    step e (origin e N) i ∈ Ico N (N+H) := by
  rw [mem_Ico]
  unfold step origin
  omega

lemma room (h : 2 ≤ H) : (H:ℝ) ≤ 4*((H/2:ℕ):ℝ) := by
  exact_mod_cast (show H ≤ 4*(H/2) by omega)

lemma start_run (he : e < 2) (hJ : J.sup (fun j => j.b.natAbs) < N)
    (h : Length β N H) (hH : 2 ≤ H) : Run J β N (H/2) (origin e N) e where
  base := by omega
  pos := by omega
  start j := (lt_of_le_of_lt (le_sup (f:=fun j => j.b.natAbs) j.property) hJ).trans_le
    (start_step e _)
  top _ hi := ((mem_Ico.mp (fits_step (N:=N) he hi)).2.le).trans (by linarith [h.2])
  long := h.1.trans (room hH)

lemma step_count (he : e < 2) (P : ℕ → Prop) (H N : ℕ) :
    ((range (H/2)).filter (fun i => P (step e (origin e N) i))).card ≤ hits e P N H := by
  apply card_le_card_of_injOn (step e (origin e N))
  · intro i hi
    obtain ⟨hr,hp⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨fits_step he (mem_range.mp hr),?_,hp⟩
    unfold step
    omega
  · intro i _ j _ hij
    unfold step at hij
    omega

lemma reach (r : WindowRate β) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ H, Length β N H → a ≤ H := by
  have ht := (tendsto_rpow_atTop r.pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (a:ℝ))] with N hn
  exact fun _ h => Nat.cast_le.mp (hn.trans h.1)

theorem full_windows (r : WindowRate β) (he : e < 2) (P : ℕ → Prop)
    (h : ∃ c > (0:ℝ), ∀ᶠ H : ℕ in atTop, ∀ {N l}, Run J β N H l e →
      H * c ≤ ((range H).filter (fun i => P (step e l i))).card) :
    Frequent β e P := by
  obtain ⟨c,hc,hh⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.mp hh
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [reach r (2*a+2),eventually_gt_atTop (J.sup fun j => j.b.natAbs)]
    with N hn hj
  intro H hH
  have ht := hn H hH
  have hr := start_run he hj hH (by omega)
  have hb := ha (H/2) (by omega) hr
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (step_count he P H N)
  exact le_trans (by nlinarith [room (H:=H) (by omega)]) (hb.trans hu)

namespace Arena

theorem attain {A : Arena} {E : Curve} {F : Completion} {v : A.Vectors J} {ε : ℝ}
    (g : ClassicalData E F) (h : P3 F) (m : MellinInput) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < A.K.lo) (hv : A.admissible v)
    (he : e < 2) (hε : 0 < ε) : Frequent β e (A.near E v ε) :=
  full_windows (J:=J) r he _ (uniform_run g h m C r ha hv e hε)

end Arena

end Degree
