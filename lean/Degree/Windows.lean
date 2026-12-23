import Degree.ExactParity

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {J : Finset Line} {β b : ℝ} {e : ℕ} {P Q : ℕ → Prop}

theorem exact_windows (r : WindowRate β) (he : e < 2) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (h : OnRuns J β e (fun n => if P n then 1 else 0) b) :
    WindowLimit β e P (b/2) := by
  intro δ hd
  obtain ⟨a,ha⟩ := eventually_atTop.mp (h δ hd)
  obtain ⟨u,hu⟩ := exists_nat_gt (4/δ)
  filter_upwards [reach r (2*a+u+2),eventually_gt_atTop (J.sup fun j => j.b.natAbs)]
    with N hn hj
  intro H hH
  have ht := hn H hH
  have hu' : (u:ℝ) ≤ H := by exact_mod_cast (show u ≤ H by omega)
  exact error_step he hb hd ((div_lt_iff₀ hd).mp (hu.trans_le hu'))
    (ha (H/2) (by omega) (start_run he hj hH (by omega)))

theorem WindowLimit.transport (h : WindowLimit β e P b)
    (ht : ∀ᶠ n : ℕ in atTop, P n ↔ Q n) : WindowLimit β e Q b := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp ht
  intro δ hd
  filter_upwards [h δ hd,eventually_ge_atTop a] with N hN hn
  intro H hH
  have he : hits e P N H = hits e Q N H := by
    unfold hits
    congr 1
    exact filter_congr (fun i hi => and_congr_right
      fun _ => ha _ (hn.trans (mem_Ico.mp hi).1))
  rw [← he]
  exact hN _ hH

theorem WindowLimit.positive (h : WindowLimit β e P b) (r : WindowRate β)
    (hf : Frequent β e P) : 0 < b := by
  obtain ⟨c,hc,ht⟩ := hf
  obtain ⟨N,⟨h0,h1⟩,h2⟩ := (((eventually_gt_atTop (0:ℕ)).and ht).and
    (h _ (half_pos hc))).exists
  have hN := r.full h0
  have hu : c ≤ (hits e P N N:ℝ)/N := (le_div_iff₀ (hN.pos h0)).mpr (by rw [mul_comm];exact h1 _ hN)
  linarith [(abs_lt.mp (h2 _ hN)).2]

end Degree
