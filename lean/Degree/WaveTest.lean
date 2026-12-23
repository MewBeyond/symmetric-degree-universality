import Degree.SampleLog

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real MeasureTheory
open scoped ContDiff
namespace Scalar

abbrev Param := ℝ × ℂ

def test (p : Param) (y : ℝ) : ℂ :=
  (profile p.1 y:ℂ) * Complex.exp (p.2*y)

lemma smooth_test : ContDiff ℝ ∞ (Function.uncurry test) := by
  apply ContDiff.mul
  · exact Complex.ofRealCLM.contDiff.comp (profile_smooth.comp
      ((contDiff_fst.fst).prodMk contDiff_snd))
  · exact (contDiff_fst.snd.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp

lemma deriv_uncurry {f : Param → ℝ → ℂ}
    (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (fun p => deriv (f p))) := by
  let u (p : Param × ℝ) := f p.1
  have hu : ContDiff ℝ ∞ (Function.uncurry u) :=
    h.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact hu.fderiv_apply contDiff_snd (contDiff_const (c:=(1:ℝ))) (by simp)

lemma smooth_iter (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (fun p => iteratedDeriv n (test p))) := by
  induction n with
  | zero => simpa using smooth_test
  | succ n ih =>
    simp_rw [iteratedDeriv_succ]
    exact deriv_uncurry ih

lemma smooth_single (p : Param) : ContDiff ℝ ∞ (test p) :=
  smooth_test.comp (contDiff_const.prodMk contDiff_id)

lemma away {p : Param} {x : ℝ} (hx : x ∉ Set.Icc 0 (2*L)) : test p x = 0 := by
  have ht : bump x = 0 := not_not.mp fun he => hx (bump_support he)
  simp [test,profile,ht]

lemma iter_support (p : Param) (n : ℕ) :
    Function.support (iteratedDeriv n (test p)) ⊆ Set.Icc 0 (2*L) := by
  intro x hx
  by_contra hn
  have he : test p =ᶠ[𝓝 x] (fun _ => (0:ℂ)) :=
    Eventually.mono (eventually_mem_set.mpr (isClosed_Icc.isOpen_compl.mem_nhds hn))
      fun _ h => away h
  have hz : iteratedDeriv n (fun _ : ℝ => (0:ℂ)) = fun _ => 0 := by
    clear hx
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ,ih];simp
  exact hx ((he.iteratedDeriv_eq n).trans (congrFun hz x))

lemma test_int (p : Param) (n : ℕ) : Integrable (iteratedDeriv n (test p)) :=
  ((smooth_single p).continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (iter_support p n))

end Scalar

end Degree
