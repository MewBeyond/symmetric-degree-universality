import Degree.Residue

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma u_limit : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))

lemma place_limit (x t : ℝ) :
    Tendsto (fun u => slot x + approach t u) (𝓝[>] 0) (𝓝 (slot x + approach t 0)) :=
  tendsto_const_nhds.add (approach_lim _)

lemma power_limit {n : ℕ} (hn : 0 < n) :
    Tendsto (fun u : ℝ => (u:ℂ)^n) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_pow hn.ne'] using u_limit.pow n

lemma test_residue {m n : ℕ} (hn : n ≤ m) (x t : ℝ) :
    Tendsto (fun u : ℝ => (u:ℂ)^(m+1) *
      (lead n / (slot x+approach t u-1)^(n+1))) (𝓝[>] 0)
      (𝓝 (if x = t ∧ n = m then lead n else 0)) := by
  by_cases hx : x = t
  · subst x
    have he : ∀ᶠ u : ℝ in 𝓝[>] 0, (u:ℂ)^(m+1) *
        (lead n / (slot t+approach t u-1)^(n+1)) = (u:ℂ)^(m-n) * lead n := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hh : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < u from hu).ne'
      rw [show slot t+approach t u-1 = (u:ℂ) by unfold slot approach;ring,
        show m+1 = (m-n)+(n+1) by omega,pow_add]
      field_simp
    refine Tendsto.congr' (EventuallyEq.symm he) ?_
    rcases hn.eq_or_lt with h|h
    · subst m; simp
    · simpa [h.ne] using (power_limit (Nat.sub_pos_of_lt h)).mul_const (lead n)
  · have he : slot x + approach t 0 - 1 ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp [slot,approach] at this
      exact hx (by linarith)
    have ht := tendsto_const_nhds (x:=lead n) |>.div
      (((place_limit x t).sub_const 1).pow (n+1)) (pow_ne_zero _ he)
    simpa [hx] using (power_limit (Nat.succ_pos m)).mul ht

lemma test_jet {m n : ℕ} (hn : n ≤ m) (x t : ℝ) :
    Tendsto (fun u : ℝ => (u:ℂ)^(m+1) *
      iteratedDeriv n zLog (slot x + approach t u)) (𝓝[>] 0)
      (𝓝 (if x = t ∧ n = m then lead n else 0)) := by
  have hw : 1 ≤ (slot x+approach t 0).re := by simp
  have hl := (iter_analytic (reg_analytic _ hw) n).continuousAt.tendsto.comp (place_limit x t)
  have hd := (test_residue hn x t).sub ((power_limit (Nat.succ_pos m)).mul hl)
  rw [zero_mul,sub_zero] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have he : 1 < (slot x+approach t u).re := by simp [show 0 < u from hu]
  rw [zeta_derivs he,mul_sub]
  rfl

end Degree
