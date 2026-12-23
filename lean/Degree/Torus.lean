import Degree.Valuation
import Degree.Phase
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Rotation

variable {P : Type} [Fintype P]

abbrev Board (P : Type) := P → Circle

def tone (n : P → ℤ) (z : Board P) := ∏ i, z i ^ n i

def mode (n : P → ℤ) : C(Board P,ℂ) where
  toFun z := tone n z
  continuous_toFun := continuous_subtype_val.comp (continuous_finset_prod univ fun i _ =>
    (continuous_apply i).zpow (n i))

lemma mode_norm (n : P → ℤ) (z : Board P) : ‖mode n z‖ = 1 :=
  Circle.norm_coe _

lemma mode_add (n m : P → ℤ) : mode (n+m) = mode n * mode m := by
  apply ContinuousMap.ext
  intro z
  change (↑(tone _ _) : ℂ) = ↑(tone n z) * ↑(tone m z)
  simp only [tone,Pi.add_apply,zpow_add,prod_mul_distrib,Circle.coe_mul]

lemma mode_neg (n : P → ℤ) : mode (-n) = star (mode n) := by
  apply ContinuousMap.ext
  intro z
  change (↑(tone _ _) : ℂ) = conj (tone n z:ℂ)
  simp only [tone,Pi.neg_apply,zpow_neg,prod_inv_distrib,Circle.coe_inv_eq_conj]

lemma mode_zero : mode (0 : P → ℤ) = 1 := by
  apply ContinuousMap.ext
  intro z
  change (↑(tone (0 : P → ℤ) z) : ℂ) = 1
  simp [tone]

lemma mode_mul (n : P → ℤ) (x y : Board P) : mode n (x*y) = mode n x * mode n y := by
  change (↑(tone _ _) : ℂ) = ↑(tone n x) * ↑(tone n y)
  simp only [tone,Pi.mul_apply,mul_zpow,prod_mul_distrib,Circle.coe_mul]

lemma mode_pow (n : P → ℤ) (x : Board P) (k : ℕ) : mode n (x^k) = mode n x ^ k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    change (↑(tone n 1) : ℂ) = 1
    simp [tone]
  | succ k ih => rw [pow_succ,pow_succ,mode_mul,ih]

lemma mode_coord [DecidableEq P] (i : P) (z : Board P) :
    mode (fun j => if j = i then 1 else 0) z = (z i : ℂ) := by
  change (↑(∏ j, z j ^ (if j = i then (1:ℤ) else 0)) : ℂ) = _
  congr 1
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end Rotation

end Degree
