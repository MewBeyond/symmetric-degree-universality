import Degree.Tone
import Degree.Curve

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

lemma charE_traceZero (d r : ℕ) :
    charE d (r*(π/2)) = if Even r then dim d else (-1:ℝ)^d := by
  have hz : cis π = -1 := Complex.exp_pi_mul_I
  have he (j : ℕ) : cos (2*(j+1:ℝ)*(r*(π/2))) = ((-1:ℝ)^r)^(j+1) := by
    rw [← cis_re,
      show 2*((j:ℝ)+1)*(r*(π/2))= ((j+1:ℕ):ℝ)*(r*π) by push_cast;ring, ← cis_pow,← cis_pow,hz]
    norm_cast
  induction d with
  | zero => simp [dim]
  | succ d ih =>
    rw [charE_succ, he, ih]
    split_ifs with hr
    · rw [hr.neg_one_pow, one_pow]; unfold dim; push_cast;ring
    · rw [(Nat.not_even_iff_odd.mp hr).neg_one_pow,pow_succ]
      ring

lemma Curve.SS.character {E : Curve} {p : ℕ} (hp : E.SS p) (d r : ℕ) :
    charE d (r*E.θ p) = if Even r then dim d else (-1:ℝ)^d := by
  rw [hp.angle,charE_traceZero]

lemma Curve.SS.first {E : Curve} {p : ℕ} (hp : E.SS p) (d : ℕ) :
    charE d (E.θ p) = (-1:ℝ)^d := by simpa using hp.character d 1

end Degree
