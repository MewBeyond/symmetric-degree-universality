import Degree.Isolated
import Mathlib.Analysis.Calculus.LogDeriv

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Subtract all poles of a logarithmic derivative on a compact.
Only finitely many shifts will enter the continuation argument. -/
lemma subtract_factors (t : Finset ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : f 1 ≠ 0) :
    ∃ (m : ℂ → ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧
      (∀ z, f z ≠ 0 ∨ z ∈ t → g z ≠ 0) ∧
      ∀ z, f z ≠ 0 → logDeriv f z = logDeriv g z +
        ∑ a ∈ t, (m a:ℂ) * (z-a)⁻¹ := by
  induction t using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨fun _ => 0,f,hf,fun _ h => h.resolve_right (notMem_empty _),
      fun _ _ => by simp⟩
  | @insert a t ha ih =>
    obtain ⟨n,u,hu,ha',eqn⟩ := extract_factor hf hp a
    have ho (z : ℂ) (h : f z ≠ 0) : (z-a)^n ≠ 0 ∧ u z ≠ 0 := by
      rw [eqn] at h
      exact mul_ne_zero_iff.mp h
    obtain ⟨m,g,hg,hne,he⟩ := ih hu (ho _ hp).2
    refine ⟨Function.update m a n,g,hg,fun z hz => hne _ ?_,fun z hz => ?_⟩
    · rcases hz with hz|hz
      · exact Or.inl (ho z hz).2
      rcases mem_insert.mp hz with rfl|h
      · exact Or.inl ha'
      · exact Or.inr h
    obtain ⟨hv,hw⟩ := ho z hz
    have hd : DifferentiableAt ℂ (fun w => w-a) z := differentiableAt_id.sub_const a
    have hl : logDeriv (fun w => w-a) z = (z-a)⁻¹ := by
      rw [logDeriv_apply,deriv_sub_const,deriv_id'',one_div]
    have ht : (∑ b ∈ t, (Function.update m a n b:ℂ) * (z-b)⁻¹) =
        ∑ b ∈ t, (m b:ℂ) * (z-b)⁻¹ :=
      sum_congr rfl (fun b hb => by rw [Function.update_of_ne
        (show b ≠ a from fun h => ha (h ▸ hb))])
    rw [sum_insert ha,Function.update_self,ht,eqn,logDeriv_mul (f:=fun w => (w-a)^n) z hv hw (hd.pow n) (hu z),
      logDeriv_fun_pow hd,hl,he z hw]
    ring

end Degree
