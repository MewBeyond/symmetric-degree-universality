import Degree.Band
import Degree.Fejer

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma sq_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (#s:ℝ)*∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

namespace Angles

open Real Fejer

variable {D L J a : ℕ} {A Q : ℝ} {s : Finset ℕ} {x w : ℕ → ℝ}

def envelope (w x : ℕ → ℝ) (L : ℕ) (p : ℕ) := w p * fieldW L (x p)

def freq (x : ℕ → ℝ) (a : ℕ) (u : ℕ × Bool) :=
  if u.2 then 4*a*x u.1 else -(4*a*x u.1)

def signs (s : Finset ℕ) := s ×ˢ (univ : Finset Bool)

def dominant (s : Finset ℕ) (w x : ℕ → ℝ) (a L : ℕ) : ℝ → ℂ :=
  packet (signs s) (freq x a) (fun u => (envelope w x L u.1 : ℂ))

lemma fold_signs (i j : ℕ) :
    dominant s w x a L ((i:ℝ)-j) =
    (↑(2*∑ k ∈ range (L+1), testSum s w x a (2^k) i j):ℂ) := by
  have he (t : ℝ) : cis t + cis (-t) = (↑(2*cos t):ℂ) := by
    rw [cis_neg,Complex.add_conj,cis_re]
  unfold dominant packet signs
  rw [sum_product]
  simp only [Fintype.sum_bool, freq, if_true, Bool.false_eq_true, if_false, mul_neg, ← mul_add,he]
  unfold testSum
  rw [sum_comm (s:=range _) (t:=s), mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [envelope, fieldW, ← sum_mul, ← mul_sum]
  push_cast
  ring

lemma Tests.field_row (h : Tests s x w D A Q) (ha : 0 < a)
    (hd : 4*a*J+2*2^L ≤ D) {j : ℕ} (hj : j < 2*J) :
    (∑ i ∈ range (2*J), ‖dominant s w x a L ((i:ℝ)-j)‖^2) ≤
      4*((L:ℝ)+1)^2*(4*J*Q^2 + 24*A^2) := by
  have hv (i : ℕ) : ‖dominant s w x a L ((i:ℝ)-j)‖^2 ≤
      4*((L:ℝ)+1)*∑ k ∈ range (L+1), (testSum s w x a (2^k) i j)^2 := by
    rw [fold_signs, Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
    rw [mul_assoc]
    norm_num
    simpa using sq_sum (range (L+1)) (fun k => testSum s w x a (2^k) i j)
  refine (sum_le_sum fun i _ => hv i).trans ?_
  rw [← mul_sum, sum_comm]
  have hw : (∑ k ∈ range (L+1), ∑ i ∈ range (2*J), (testSum s w x a (2^k) i j)^2) ≤
      ∑ _k ∈ range (L+1), (4*J*Q^2 + 24*A^2) := by
    refine sum_le_sum fun k hk => h.row (by positivity) ha ?_ hj
    refine le_trans ?_ hd
    gcongr
    · decide
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans (le_of_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

end Angles

end Degree
