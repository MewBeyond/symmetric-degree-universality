import Degree.Logarithm

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

def localSeries (E : Curve) (d p : ℕ) (s : ℂ) (n : ℕ) :=
  (charE d (((n+1:ℕ):ℝ)*E.θ p):ℂ) * atom p s^(n+1) / ((n+1:ℕ):ℂ)

lemma prime_summable (E : Curve) (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p => primeWave E d p s) :=
  Summable.of_norm_bounded
    ((Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)).mul_left (dim d))
    (fun p => prime_wave_norm E d p s)

/-- The right Euler germ with every local branch fixed. -/
theorem raw_germ (E : Curve) (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    raw E d s =
      ∑' p, if E.Good p then ∑' n, localSeries E d p s n else 0 := by
  have ht := (full_normal E d).sum (by linarith : 1/2 < s.re)
  rw [raw,primary_germ _ _ hs,ht.tsum_prod,← (prime_summable E d hs).tsum_add ht.prod]
  refine tsum_congr fun p => ?_
  by_cases h : E.Good p
  · have eqn : (fun n => fullCell E d (p,n) s) =
        fun n => localSeries E d p s (n+1) := by
      funext n
      simp [localSeries,fullCell,h,tailChar,logCell,mul_div_assoc,Nat.add_assoc]
    have hv : Summable (localSeries E d p s) := by
      rw [← summable_nat_add_iff 1,← eqn]
      exact ht.prod_factor p
    rw [if_pos h,eqn,hv.tsum_eq_zero_add]
    simp [localSeries,primeWave,h,mul_comm]
  · simp [h,primeWave,fullCell]

theorem raw_unique {E : Curve} {d : ℕ} (h : SmoothPrime E) (hd : 0 < d)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (half (1/2)))
    (he : ∀ s : ℂ, 1 < s.re →
      f s = ∑' p, if E.Good p then ∑' n, localSeries E d p s n else 0) :
    Set.EqOn f (raw E d) (half (1/2)) := by
  have h1 : (1:ℝ) < (2:ℂ).re := by norm_num
  exact (hf.analyticOnNhd (open_half _)).eqOn_of_preconnected_of_eventuallyEq
    ((raw_hol h hd).analyticOnNhd (open_half _)) (convex_half _).isPreconnected
    (z₀ := 2) (show 1/2 < (2:ℂ).re by norm_num)
    (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨half 1,(open_half _).mem_nhds h1,fun s hs => (he s hs).trans (raw_germ E d hs).symm⟩)

end Degree
