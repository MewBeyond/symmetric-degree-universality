import Degree.Laws

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Law

variable {D : ℕ} {P : Type} [Fintype P] (μ : P → Law D)

def weight (x : P → Fin D) : ℝ := ∏ p, (μ p).w (x p)

lemma weight_nn (x : P → Fin D) : 0 ≤ weight μ x :=
  prod_nonneg fun p _ => (μ p).nn _

variable [DecidableEq P]

lemma total : ∑ x, weight μ x = 1 := by
  classical
  unfold weight
  rw [← Fintype.prod_sum (fun p => (μ p).w)]
  simp [mass]

lemma factor (f : P → Fin D → ℝ) :
    (∑ x : P → Fin D, weight μ x * ∏ p, f p (x p)) = ∏ p, (μ p).avg (f p) := by
  classical
  simp only [weight,← prod_mul_distrib,avg,smul_eq_mul]
  exact (Fintype.prod_sum (fun p k => (μ p).w k * f p k)).symm

lemma cross {f : P → Fin D → ℝ} (h : ∀ p, (μ p).avg (f p) = 0)
    {p q : P} (hne : p ≠ q) :
    (∑ x : P → Fin D, weight μ x * (f p (x p) * f q (x q))) = 0 := by
  classical
  let t (i : P) (k : Fin D) := (if i = p then f i k else 1) * (if i = q then f i k else 1)
  have ht (x : P → Fin D) : ∏ i, t i (x i) = f p (x p) * f q (x q) := by
    unfold t
    rw [prod_mul_distrib,Fintype.prod_ite_eq' p (fun i => f i (x i)),
      Fintype.prod_ite_eq' q (fun i => f i (x i))]
  simp_rw [← ht]
  rw [factor]
  exact prod_eq_zero (mem_univ p) (by simpa [t,hne] using h p)

lemma choose_lt {f : (P → Fin D) → ℝ} {δ : ℝ}
    (h : ∑ x, weight μ x * f x < δ) : ∃ x, f x < δ := by
  by_contra! hn
  have he := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (hn x) (weight_nn μ x))
  rw [← sum_mul,total,one_mul] at he
  exact h.not_ge he

lemma bound (ν : Law D) {f : Fin D → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |ν.avg f| ≤ B := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i, ν.w i * B := sum_le_sum fun i _ => by
      rw [smul_eq_mul,abs_mul,abs_of_nonneg (ν.nn i)]
      exact mul_le_mul_of_nonneg_left (h i) (ν.nn i)
    _ = _ := by rw [← sum_mul,ν.mass,one_mul]

lemma center (ν : Law D) (f : Fin D → ℝ) :
    ν.avg (fun i => f i - ν.avg f) = 0 := by
  unfold avg
  rw [sum_congr rfl (fun i _ => smul_sub (ν.w i) _ _),sum_sub_distrib,
    ← sum_smul,ν.mass,one_smul,sub_self]

end Law

end Degree
