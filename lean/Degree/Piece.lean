import Degree.Field
import Degree.Tone

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Angles

open Fejer Real

def coeff (x : ℕ → ℝ) (d : ℕ) (c : ℕ → ℂ) (u : ℕ × Bool) : ℂ :=
  let v := carrier (x u.1) * cis (2*d*x u.1)
  c u.1 * ((if u.2 then v else conj v)/2)

def sample (s : Finset ℕ) (x : ℕ → ℝ) (c : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ p ∈ s, c p * charE d (x p)

variable {D J L a : ℕ} {A Q B : ℝ} {s : Finset ℕ} {x w : ℕ → ℝ} {c : ℕ → ℂ}

lemma Tests.packet (h : Tests s x w D A Q) (c : ℕ → ℂ) (a d i : ℕ) :
    sample s x c (d+2*a*i) = Fejer.packet (signs s) (freq x a) (coeff x d c) i := by
  unfold sample Fejer.packet signs
  rw [sum_product]
  apply sum_congr rfl
  intro p hp
  rw [Fintype.sum_bool,tone_split (h.regular p hp)]
  simp only [coeff,freq,Bool.false_eq_true,if_true,if_false,mul_add,mul_assoc]

lemma Tests.major (h : Tests s x w D A Q) (d : ℕ)
    (hc : ∀ p ∈ s, ‖c p‖*|sin (x p)|⁻¹ ≤ B*envelope w x L p) :
    ∀ u ∈ signs s, ‖coeff x d c u‖ ≤ B*envelope w x L u.1 := by
  rintro ⟨p,b⟩ hu
  have hp := (mem_product.mp hu).1
  refine le_trans ?_ (hc p hp)
  have h1 := norm_carrier (h.regular p hp)
  cases b <;> simp [coeff,h1] <;> nlinarith [mul_nonneg
    (norm_nonneg (c p)) (inv_nonneg.mpr (abs_nonneg (sin (x p))))]

theorem Tests.piece (h : Tests s x w D A Q) (a d : ℕ) (ha : 0 < a)
    (hJ : 0 < J) (hd : 4*a*J+2*2^L ≤ D)
    (hc : ∀ p ∈ s, ‖c p‖*|sin (x p)|⁻¹ ≤ B*envelope w x L p) {K : ℕ} (hk : K ≤ J) :
    (∑ i ∈ range K, ‖sample s x c (d+2*a*i)‖^2) ≤
      8*B^2*((L:ℝ)+1)^2*(4*J*Q^2 + 24*A^2) := by
  simp_rw [h.packet c a d]
  have hp : (0:ℝ) < J := by exact_mod_cast hJ
  apply le_of_mul_le_mul_left _ hp
  refine (dominate hk _).trans ((enlarge _ _ _ _ _ (h.major d hc)).trans ?_)
  have he (u : ℝ) :
      Fejer.packet (signs s) (freq x a) (fun v => (↑(B*envelope w x L v.1):ℂ)) u =
      B * dominant s w x a L u := by
    simp only [dominant,Fejer.packet,Complex.ofReal_mul,mul_assoc,mul_sum]
  unfold energy
  simp only [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_sum]
  have hu := sum_le_sum fun j hj => h.field_row ha hd (mem_range.mp
      (show j ∈ range (2*J) from hj))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hu
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg B)).trans (le_of_eq ?_)
  ring

end Angles

end Degree
