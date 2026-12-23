import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.GoingUp
import Degree.Curve
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Ideal.Maximal

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-! A prime ideal in the common ring of algebraic integers detects one
coordinate of any putative multiplicative relation. -/

namespace Places

abbrev Integers := integralClosure ℤ ℂ

lemma above {p : ℕ} (hp : p.Prime) :
    ∃ Q : Ideal Integers, Q.IsPrime ∧ ∀ t : ℤ, (t : Integers) ∈ Q ↔ (p:ℤ) ∣ t := by
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  haveI : P.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have inj : Function.Injective (algebraMap ℤ Integers) := by
    rw [algebraMap_int_eq]
    exact Int.cast_injective
  obtain ⟨Q,_,hq,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal Integers)
    (by rw [Ideal.comap_bot_of_injective _ inj]; exact bot_le)
  refine ⟨Q,hq,fun t => ?_⟩
  change (algebraMap ℤ Integers) t ∈ Q ↔ _
  rw [← Ideal.mem_comap, he]
  exact Ideal.mem_span_singleton

open Polynomial in
lemma integral {a : ℤ} {p : ℕ} {x y : ℂ} (hs : x+y = a) (hm : x*y = p) :
    x ∈ Integers := by
  rw [Integers, mem_integralClosure_iff]
  refine ⟨X^2 - (C a * X - C (p:ℤ)), monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  · change aeval x (X^2 - (C a * X - C (p:ℤ))) = 0
    simp
    rw [← hs, ← hm]
    ring

lemma integral_pair {a : ℤ} {p : ℕ} {x y : ℂ} (hs : x+y = a) (hm : x*y = p) :
    ∃ A B : Integers, A+B = a ∧ A*B = p ∧ (A:ℂ) = x ∧ (B:ℂ) = y := by
  refine ⟨⟨x,integral hs hm⟩,⟨y,integral (by rw [add_comm];exact hs) (by rw [mul_comm];exact hm)⟩,
    ?_,?_,rfl,rfl⟩
  · apply Subtype.ext
    simpa using hs
  · apply Subtype.ext
    simpa using hm

end Places

end Degree
