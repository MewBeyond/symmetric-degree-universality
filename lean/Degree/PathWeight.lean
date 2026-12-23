import Degree.Rows

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def lagCos (j : ℤ) (x : ℝ) := cos (2 * j * x)

def pathWeight (j : ℤ) : ℝ :=
  if j.natAbs = 0 then 1 else if j.natAbs = 1 then -(1/2) else 0

lemma lag_nat (j : ℤ) (x : ℝ) : lagCos j x = cos (2 * j.natAbs * x) := by
  rw [lagCos,Int.cast_natAbs,Int.cast_abs,abs_eq_max_neg]
  rcases le_total (j:ℝ) (-(j:ℝ)) with h|h
  · rw [max_eq_right h,mul_neg,neg_mul,cos_neg]
  · rw [max_eq_left h]

variable {E : Curve} {F : Completion}

lemma Represents.step {f g : ℝ → ℝ} {c e : ℝ}
    (h : Represents E f c) (t : Represents E g e) :
    Represents E (fun x => (f x - g x)/2) ((c-e)/2) := by
  obtain ⟨U,hu,hU⟩ := h
  obtain ⟨V,hv,hV⟩ := t
  refine ⟨fun s => (U s-V s)/2, (hu.sub hv).div_const _,fun s hs => ?_⟩
  rw [show (((c-e)/2:ℝ):ℂ) * zLog s + (U s - V s)/2 =
      (c*zLog s + U s - (e*zLog s + V s))/2 by push_cast; ring]
  refine (((hU _ hs).sub (hV _ hs)).div_const (2:ℂ)).congr_fun (fun p => ?_)
  unfold angular
  split <;> push_cast <;> ring

theorem cosine_column (g : ClassicalData E F) (h : P3 F) (ht : ThinSS E) (j : ℤ) :
    Represents E (lagCos j) (pathWeight j) := by
  have h0 := trivial_row ht
  cases hj : j.natAbs with
  | zero =>
    rw [show lagCos j = charE 0 from funext fun x => by simp [lag_nat,hj]]
    simpa [pathWeight,hj] using h0
  | succ n =>
    have hc : Represents E (charE n) (if n = 0 then 1 else 0) := by
      by_cases hn : n = 0
      · simpa [hn] using h0
      · simpa [hn] using regular_row g h ht (Nat.pos_of_ne_zero hn)
    rw [show lagCos j = (fun x => (charE (n+1) x - charE n x)/2) from
      funext fun x => by rw [lag_nat,hj,charE_succ];push_cast;ring]
    have hw : pathWeight j = (0 - (if n = 0 then 1 else 0))/2 := by
      by_cases hn : n = 0 <;> simp [pathWeight,hj,hn,div_eq_mul_inv]
    rw [hw]
    exact (regular_row g h ht n.succ_pos).step hc

end Degree
