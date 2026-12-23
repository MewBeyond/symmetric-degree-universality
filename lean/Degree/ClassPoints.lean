import Degree.Curve
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.Ideal.GoingUp

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-! Data at the non-CM rational j-invariant. Discriminants are stored by
positive magnitude. No prime-counting information occurs here. -/

namespace CM

open Real

abbrev Form := ℕ × ℤ × ℕ

def reduced (d : ℕ) (u : Form) : Prop :=
  0 < u.1 ∧ u.2.1.natAbs ≤ u.1 ∧ u.1 ≤ u.2.2 ∧ d+u.2.1.natAbs^2 = 4*u.1*u.2.2

/-- The classical class polynomial data. The factor at a reduced form is
the numerator of the fixed j-invariant minus its denominator times the
singular modulus. The last field allows a larger order in the lift. -/
structure Points (E : Curve) where
  classes : ℕ → Finset Form
  factor : Form → ℂ
  value : ℕ → ℤ
  cost : ℝ
  positive : 0 < cost
  shape : ∀ d, 0 < d → ∀ u ∈ classes d, reduced d u
  nonCM : ∀ d, 0 < d → ∀ u ∈ classes d, factor u ≠ 0
  integral : ∀ d, 0 < d → (value d : ℂ) = ∏ u ∈ classes d, factor u
  cusp : ∀ d, 0 < d → ∀ u ∈ classes d,
    log ‖factor u‖ ≤ cost * (1 + √d/u.1)
  lift : ∀ p, E.Ord p → ∃ d f : ℕ, 0 < d ∧ 0 < f ∧
    E.disc p = d*f^2 ∧ (p:ℤ) ∣ value d

variable {E : Curve}

lemma Points.nonzero (C : Points E) {d : ℕ} (hd : 0 < d) : C.value d ≠ 0 := by
  have he : (C.value d:ℂ) ≠ 0 := by
    rw [C.integral d hd,prod_ne_zero_iff]
    exact C.nonCM d hd
  exact_mod_cast he

lemma Points.disjoint (C : Points E) (Y : ℕ) :
    (↑(Icc 1 Y : Finset ℕ) : Set ℕ).PairwiseDisjoint C.classes := by
  intro i hi j hj ne
  apply Finset.disjoint_left.mpr
  intro u h1 h2
  have hu := (C.shape i (mem_Icc.mp hi).1 u h1).2.2.2
  have hv := (C.shape j (mem_Icc.mp hj).1 u h2).2.2.2
  exact ne (by omega)

def stock (T a : ℕ) : Finset Form :=
  ({a} : Finset ℕ) ×ˢ (Icc (-(a:ℤ)) a ×ˢ Icc 1 (T^2/a))

lemma fits {T d : ℕ} {u : Form} (hd : d ≤ T^2) (hr : reduced d u) :
    u.1 ∈ Icc 1 T ∧ u ∈ stock T u.1 := by
  rcases u with ⟨a,b,c⟩
  obtain ⟨ha,hb,hc,he⟩ := hr
  dsimp at ha hb hc he
  have hu : a*c ≤ T^2 := by
    nlinarith [Nat.mul_le_mul_left a hc,Nat.pow_le_pow_left hb 2]
  have hv : a ≤ T := by nlinarith
  refine ⟨mem_Icc.mpr ⟨ha,hv⟩,mem_product.mpr
    ⟨mem_singleton_self _,mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ⟨ha.trans_le hc,?_⟩⟩⟩⟩
  · dsimp
    omega
  · exact (Nat.le_div_iff_mul_le ha).mpr ((Nat.mul_comm _ _).le.trans hu)

end CM

end Degree
