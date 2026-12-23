import Degree.Affine
import Degree.Balance

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

def step (e l i : ℕ) := 2*(l+i)+e

namespace Line

def mark (j : Line) (e : ℕ) : ℂ := (-1:ℂ) ^ j.eval e

def ceiling (j : Line) : ℝ := 2*(j.a:ℝ)+j.b.natAbs+1

lemma ceiling_ge (j : Line) : 1 ≤ j.ceiling := by unfold ceiling; linarith

lemma step_sign (j : Line) {l e : ℕ} (h : 0 ≤ j.eval (2*l+e)) :
    (-1:ℂ) ^ j.index (2*l+e) = j.mark e := by
  have ht : j.eval (2*l+e) = 2 * (j.a * (l:ℤ)) + j.eval e := by
    unfold eval
    push_cast
    ring
  rw [index,← zpow_natCast,Int.toNat_of_nonneg h,ht,zpow_add₀ (by norm_num),
    zpow_mul,show (-1:ℂ)^(2:ℤ)=1 by norm_num,one_zpow,one_mul]
  rfl

lemma index_pos {j : Line} {n : ℕ} (h : 0 < j.eval n) : 0 < j.index n := by
  unfold index
  omega

lemma eval_pos (j : Line) {n : ℕ} (h : j.b.natAbs < n) : 0 < j.eval n := by
  have ht := Nat.le_mul_of_pos_left n j.pos
  unfold eval
  rw [← Nat.cast_mul]
  omega

lemma step_pos {j : Line} {e l : ℕ} (h : j.b.natAbs < step e l 0) (i : ℕ) :
    0 < j.eval (step e l i) := j.eval_pos (by unfold step at *;omega)

lemma step_formula {j : Line} {e l : ℕ} (h : j.b.natAbs < step e l 0) (i : ℕ) :
    j.index (step e l i) = j.index (step e l 0) + 2*j.a*i := by
  have he : j.eval (step e l i) = j.eval (step e l 0) + ((2*j.a*i:ℕ):ℤ) := by
    unfold eval step
    push_cast
    ring
  rw [index,he,Int.toNat_add (step_pos h 0).le (by positivity),Int.toNat_natCast]
  rfl

lemma index_cap (j : Line) {n N : ℕ} (hn : n ≤ 2*N) (hN : 0 < N) :
    (j.index n : ℝ) ≤ j.ceiling * N := by
  have hi : j.index n ≤ j.a * n + j.b.natAbs := by
    unfold index eval
    rw [← Nat.cast_mul]
    omega
  have hb := Nat.le_mul_of_pos_right j.b.natAbs hN
  have ht := hi.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hn) hb)
  apply le_trans (Nat.cast_le.mpr ht)
  unfold ceiling
  push_cast
  nlinarith

end Line

/-- A progression of a single parity, with H samples. -/
structure Run (J : Finset Line) (β : ℝ) (N H l e : ℕ) : Prop where
  base : 0 < N
  pos : 0 < H
  start : ∀ j : J, j.val.b.natAbs < step e l 0
  top : ∀ i < H, step e l i ≤ 2*N
  long : (N:ℝ)^β ≤ 4*H

end Degree
