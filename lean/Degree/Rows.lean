import Degree.Remove
import Mathlib.NumberTheory.LSeries.Dirichlet

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real ArithmeticFunction
variable {E : Curve} {F : Completion}

lemma L_atom (s : ℂ) (n : ℕ) :
    (vonMangoldt n:ℂ) * atom n s =
      LSeries.term (fun p => (vonMangoldt p:ℂ)) s n := by
  by_cases hn : n = 0
  · simp [hn,LSeries.term]
  rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn : (n:ℂ) ≠ 0),
    ← Complex.ofReal_natCast n,← Complex.ofReal_log (by positivity),
    ← Complex.exp_neg,← neg_mul]
  rfl

lemma trivial_row (h : ThinSS E) : Represents E (charE 0) 1 := by
  apply Represents.restrict h (v:=fun n => (vonMangoldt n:ℂ)) (g:=fun _ => 0)
    (differentiableOn_const _) zero_le_one
  · intro n
    rw [Complex.norm_real,norm_of_nonneg vonMangoldt_nonneg,one_mul]
    exact vonMangoldt_le_log
  · intro n hn
    simp [vonMangoldt_eq_zero_iff.mpr hn]
  · intro n hn
    simp [vonMangoldt_apply_prime hn.1.1]
  · intro s hs
    rw [Complex.ofReal_one,one_mul,add_zero,zLog,← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    simp_rw [L_atom]
    exact (LSeriesSummable_vonMangoldt hs).hasSum

lemma regular_row (g : ClassicalData E F) (h : P3 F) (ht : ThinSS E)
    {d : ℕ} (hd : 0 < d) : Represents E (charE d) 0 := by
  apply Represents.restrict ht (v:=fun n => F.coef d n * (Real.log n:ℝ))
    (g:=F.euler d) ((regular_euler h g hd).mono (fun z (hz : 3/4 < z.re) =>
      show 1/2 < z.re by linarith)) (dim_pos d).le
  · intro n
    rw [norm_mul,Complex.norm_real,norm_of_nonneg (log_natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (g.unitarity d hd n) (log_natCast_nonneg _)
  · intro n hn
    rw [g.support d hd n hn,zero_mul]
  · intro n hn
    have he := g.good d hd n hn.1 1 (by decide)
    simp only [pow_one,Nat.cast_one,one_mul,div_one] at he
    rw [he]
  · intro s hs
    rw [Complex.ofReal_zero,zero_mul,zero_add]
    exact g.right d hd s hs

end Degree
