import Degree.Translate
import Degree.Curve

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Angles

open Real

lemma even_cos {r : ℕ} (hr : 0 < r) (x : ℝ) :
    2*cos (4*r*x) = charE (2*r) x - charE (2*r-1) x := by
  have ht : 2*r-1+1 = 2*r := by omega
  have hh := charE_succ (2*r-1) x
  rw [ht, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at hh
  push_cast at hh
  rw [show 4*r*x=2*(2*r)*x by ring]
  linarith

variable {D M : ℕ} {A Q : ℝ} {s : Finset ℕ} {x w : ℕ → ℝ}

lemma Tests.mode (h : Tests s x w D A Q) {i j : ℕ} (hi : i < M) (hj : j < M)
    (hd : 2*M ≤ D) :
    |∑ p ∈ s, w p*cos (((i:ℝ)-j)*(4*x p))| ≤ Q + if i=j then A else 0 := by
  split_ifs with hh
  · simpa [hh] using h.bound 0 (by omega)
  let r := (i-j)+(j-i)
  have hv : 0 < r := by unfold r;omega
  have ht : 2*(∑ p ∈ s, w p*cos (((i:ℝ)-j)*(4*x p))) =
      (∑ p ∈ s, w p * charE (2*r) (x p)) - ∑ p ∈ s, w p * charE (2*r-1) (x p) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    have he : cos (((i:ℝ)-j)*(4*x p)) = cos (4*r*x p) := by
      convert gap_cos i j (2*x p) using 2 <;> dsimp only [r] <;> ring
    rw [he, mul_left_comm, even_cos hv, mul_sub]
  have ha := h.bound (2*r) (by unfold r;omega)
  have hb := h.bound (2*r-1) (by unfold r;omega)
  rw [if_neg (by omega)] at ha hb
  have hs := abs_sub _ _ |>.trans (add_le_add ha hb)
  rw [← ht, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  linarith

lemma Tests.spike (h : Tests s x w D A Q) (hd : 2*M ≤ D) :
    (∑ p ∈ s, w p*tri M (4*x p)) ≤ M*(M*Q + A) := by
  simp only [tri_cos,mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s:=s) (t:=range M)]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    (le_abs_self _).trans (h.mode (mem_range.mp hi) (mem_range.mp hj) hd)).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,sum_ite_eq]
  rw [sum_congr (s₁:=range M) (s₂:=range M) (g:=fun _ => A) rfl
    (fun i hi => by rw [if_pos hi])]
  simp [mul_add]

lemma Tests.supersingular {E : Curve} (h : Tests s E.θ w D A Q) (hd : 2*M ≤ D)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hm : 0 < M) :
    (∑ p ∈ s with E.SS p, w p) ≤ Q + A/M := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [mul_sum]
  calc
    _ = ∑ p ∈ s with E.SS p, w p * tri M (4*E.θ p) := by
      apply sum_congr rfl
      intro p ht
      rw [(mem_filter.mp ht).2.angle, show 4*(π/2)=2*π by ring]
      have hv : cis (2*π) = 1 := by
        simp [cis,Complex.exp_two_pi_mul_I]
      simp only [tri, ← cis_pow, hv, one_pow, sum_const,card_range, nsmul_eq_mul,mul_one]
      simp [mul_comm]
    _ ≤ ∑ p ∈ s, w p * tri M (4*E.θ p) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p h' _ => mul_nonneg (hw p h') (tri_pos _ _))
    _ ≤ _ := (h.spike hd).trans (le_of_eq (by field_simp))

end Angles

end Degree
