import Degree.Quantiles
import Degree.Limit
import Degree.Obstruction

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-!
# Joint universality in the symmetric-power degree

Fix one non-CM elliptic curve $E/\mathbb{Q}$ of arbitrary conductor $N_E$ and omit exactly the primes in $S=\{p:p\mid 6N_E\}$. Our only conjectural input is the zero assertion of P3, Theorem 1.2, for this curve in every positive even degree $m\ge 2$. We require no Riemann hypothesis for zeta, no Artin twists or mixed powers and no conjecture in odd degree or degree zero. Fix $0<\beta\le 1$ and either parity of $n$ in $[N,N+H)$, where $N,H$ are positive integers and $N^\beta\le H\le N$. Set $m_j(n)=2(a_j n+b_j)$ for a nonempty finite list of distinct integer pairs $(a_j,b_j)$ with $a_j\ge 1$. On a nondegenerate closed axis-parallel rectangle $K$ symmetric about the real axis in $(4+\beta)/(4+2\beta)<\Re s<1$, prescribe conjugation-symmetric holomorphic germs. Also prescribe jets through any fixed finite order at finitely many distinct points $1+it$ with $t\ge 0$, with real data at $t=0$.

## Interpretation and scope of verification

* The data in Curve describe the traces, angles and conductor of this one
  curve. Throughout, d is the half-degree. The index d represents the
  symmetric power m = 2d and dim d is 2d+1. Every invocation of P3 has d > 0.
  Its statement is the critical line for the unitary completion, using
  the arithmetic argument s+d. Source in openai/math, blob
  12fe1d7513ec9d97d2b1977f44b4a49fa674d521, lines 275–321.
* ClassicalData supplies the local and global analytic data, including
  the Euler logarithmic derivative on the right, the completed order-one
  identities with multiplicities, the real gamma logarithmic derivative
  and fixed ramification intervals. CM.Points consists of the individual
  reduced class factors, their nonvanishing, integrality, cusp estimate
  and divisibility from lifting. HasSpike records one good supersingular
  prime outside S and occurs only for positivity and real divergence.
  Their classical instantiations are explained in the paper. No
  construction of automorphic lifts or CM lifts is undertaken here.
  The zeta zero-free line and Fourier inversion come from Mathlib.
* The branch is specified by its Euler germ and uniqueness on the
  half-plane. raw E d gives the incomplete logarithm there. center E d
  removes dim d times drift E. ratio E d is a difference of canonical
  logarithms at d and d-1. The latter event requires d > 1.
* Finite sets of lines and nonnegative times implement distinctness.
  Prescription stores the functions, jets and symmetry. Ordinates below
  zero are auxiliary reflected slots. Empty boundary data are allowed.
  All real frequencies of success use the entire length H as divisor.
* FullLaw states that the limits are uniform over the lengths and all
  tolerances with absolute error. Each limiting function is continuous,
  zero up to zero and strictly increasing to one half on the positive ray.
  Its formula uses one Haar dial per ordinary prime, shared across lines
  and all harmonics. No probability law for prime angles is postulated.
-/

namespace Article

variable {E : Curve} {F : Completion} {K : Panel} {J : Finset Line}
  {T : Finset ℝ} {R : ℕ} {β ε : ℝ} {e d : ℕ}

theorem zero_statement (F : Completion) :
    P3 F ↔ ∀ m : ℕ, 2 ≤ m → Even m → ∀ z : ℂ,
      F.completed (m/2) z = 0 → z.re = 1/2 := by
  constructor
  · exact fun h m hm _ => h (m/2) (by omega)
  · intro h n hn
    have hu := h (n+n) (by omega) ⟨n,rfl⟩
    rwa [show (n+n)/2 = n by omega] at hu

theorem zero_shift (d : ℕ) (s : ℂ) :
    s.re = 1/2 ↔ (s + (d:ℂ)).re = ((2*d+1:ℕ):ℝ) / 2 := by
  simp only [Complex.add_re,Complex.natCast_re]
  push_cast
  constructor <;> intro h <;> linarith

theorem omitted (E : Curve) (p : ℕ) : E.Good p ↔ p.Prime ∧ ¬p ∣ 6*E.conductor := Iff.rfl

theorem degrees (j : Line) (n : ℕ) (hh : 0 < j.eval n) :
    (2:ℤ)*(j.index n:ℤ) = 2*((j.a:ℤ)*n+j.b) := by
  rw [Line.index,Int.toNat_of_nonneg hh.le]
  rfl

theorem event (Y : Prescription K J T R) (f : ℕ → ℂ → ℂ)
    (floor : ℤ) (n : ℕ) (x : ℝ) :
    Y.success f floor x n ↔
    ∀ j : J, floor < j.val.eval n ∧
      (⨆ s : K.body, ‖f (j.val.index n) s - Y.g j s‖) < x ∧
      ∀ t ∈ T, ∀ k ≤ R,
        ‖iteratedDeriv k (f (j.val.index n)) (slot t) - Y.c j t k‖ < x := Iff.rfl

theorem normalization (P : ℝ → ℕ → Prop) (e N H : ℕ) (x : ℝ) :
    fraction e P N H x =
      (((Ico N (N+H)).filter (fun n => n%2 = e ∧ P x n)).card:ℝ) / H := rfl

theorem branch (g : ClassicalData E F) (h : P3 F) (hd : 0 < d) :
    DifferentiableOn ℂ (raw E d) (half (1/2)) ∧
    (∀ s : ℂ, 1 < s.re → raw E d s =
      ∑' p, if E.Good p then ∑' n, localSeries E d p s n else 0) ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (half (1/2)) →
      (∀ s : ℂ, 1 < s.re → f s =
        ∑' p, if E.Good p then ∑' n, localSeries E d p s n else 0) →
      Set.EqOn f (raw E d) (half (1/2)) :=
  ⟨raw_hol (smooth_prime g h mellin) hd,fun _ => raw_germ E d,
    fun _ hf he => raw_unique (smooth_prime g h mellin) hd hf he⟩

/-- Theorem 1. -/
theorem joint (g : ClassicalData E F) (h : P3 F) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (Y : Prescription K J T R)
    (he : e < 2) : FullLaw β e (Y.success (center E) 0) (Y.proportion E e) :=
  Y.centered_law g h C r ha he

theorem joint_frequency (g : ClassicalData E F) (h : P3 F) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (Y : Prescription K J T R)
    (he : e < 2) (hε : 0 < ε) :
    0 < liminf (leastRatio β e (Y.success (center E) 0 ε)) atTop ∧
    Tendsto (leastRatio β e (Y.success (center E) 0 ε)) atTop (𝓝 (Y.proportion E e ε)) :=
  ⟨(Y.joint g h mellin C r ha he hε).liminf_pos r,
    (Y.joint_exact g h C r ha he hε).2.least r⟩

/-- Corollary 1. No drift is subtracted in the event. -/
theorem differences (g : ClassicalData E F) (h : P3 F) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (Y : Prescription K J T R)
    (he : e < 2) : FullLaw β e (Y.success (ratio E) 1) (Y.ratioProportion E e) :=
  Y.ratios_law g h C r ha he

theorem difference_frequency (g : ClassicalData E F) (h : P3 F) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < K.lo) (Y : Prescription K J T R)
    (he : e < 2) (hε : 0 < ε) :
    0 < liminf (leastRatio β e (Y.success (ratio E) 1 ε)) atTop ∧
    Tendsto (leastRatio β e (Y.success (ratio E) 1 ε)) atTop (𝓝 (Y.ratioProportion E e ε)) :=
  ⟨(Y.ratios g h mellin C r ha he hε).liminf_pos r,
    (Y.ratio_exact g h C r ha he hε).2.least r⟩

/-- Corollary 2, with strict brackets on both sides at every level. -/
theorem quantiles {P : ℝ → ℕ → Prop} {M : ℝ → ℝ} {b : ℝ}
    (h : FullLaw β e P M) (hb : b ∈ Set.Ioo (0:ℝ) (1/2)) :
    ∃! t : ℝ, (0 < t ∧ M t = b) ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, ∀ H, Length β N H →
        fraction e P N H (t-δ) < b ∧ b < fraction e P N H (t+δ) := by
  obtain ⟨t,ht,hu⟩ := h.quantile hb
  refine ⟨t,⟨ht,fun _ hd => ?_⟩,fun y hy => hu y hy.1⟩
  rw [← ht.2]
  exact h.bracket ht.1 hd

/-- Theorem 2. The normalized limit only uses the completion and P3. -/
theorem drift_law (g : ClassicalData E F) (h : P3 F) :
    TendstoLocallyUniformlyOn (fun d s => raw E d s / dim d)
      (drift E) atTop (half (1/2)) ∧
    ∀ s : ℂ, 1/2 < s.re → drift E s =
      ∑' p : ℕ, if E.SS p then -Complex.log (1 - atom p s ^ 2)/2 else 0 :=
  ⟨drift_limit (smooth_prime g h mellin),fun _ => drift_formula _⟩

theorem divergence (g : ClassicalData E F) (h : P3 F) (sp : HasSpike E)
    {a : ℝ} (ha : 1/2 < a) :
    0 < (drift E a).re ∧ (drift E a).im = 0 ∧
    Tendsto (fun d => (raw E d a).re) atTop atTop := by
  refine ⟨drift_pos sp ha,Complex.conj_eq_iff_im.mp ?_,
    raw_escapes (smooth_prime g h mellin) sp ha⟩
  rw [← drift_symm,Complex.conj_ofReal]

theorem vertical (g : ClassicalData E F) (h : P3 F) (C : CM.Points E)
    {a b : ℝ} (hab : a < b) :
    ∃ M : ℝ, ∀ d : ℕ, 0 < d → ∃ t ∈ Set.Icc a b, 1 ≤ ‖center E d (slot t) - M‖ :=
  segment_obstruction (smooth_prime g h mellin) C hab

theorem right (g : ClassicalData E F) (h : P3 F) (C : CM.Points E)
    {U : Set ℂ} (hc : IsCompact U) (hu : U ⊆ half 1) :
    ∃ B : ℝ, ∀ d : ℕ, 0 < d → ∀ s ∈ U, ‖center E d s‖ ≤ B :=
  right_bound (smooth_prime g h mellin) C hc hu

end Article

end Degree
