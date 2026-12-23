import Degree.FormWeight

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace CM

open Real
variable {E : Curve} {T : ℕ}

lemma Points.entry (C : Points E) {d : ℕ} (hd : d ∈ Icc 1 (T^2)) :
    log |(C.value d:ℝ)| ≤ ∑ u ∈ C.classes d, mass T C.cost u := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  have hv : |(C.value d:ℝ)| = ‖(C.value d:ℂ)‖ := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  rw [hv,C.integral d h1, norm_prod, Real.log_prod _ _
    (fun u hu => norm_ne_zero_iff.mpr (C.nonCM d h1 u hu))]
  refine sum_le_sum fun u hu => (C.cusp d h1 u hu).trans ?_
  have hl : √d ≤ (T:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast h2⟩
  unfold mass
  have := C.positive
  gcongr

lemma log_dvd {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) :
    log |(a:ℝ)| ≤ log |(b:ℝ)| := by
  apply log_le_log (abs_pos.mpr (by exact_mod_cast ha))
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr h)
  have hu : (a.natAbs:ℤ) ≤ b.natAbs := by exact_mod_cast ht
  rw [Int.natCast_natAbs,Int.natCast_natAbs] at hu
  exact_mod_cast hu

lemma Points.dvd (C : Points E) {s : Finset ℕ} (hs : ∀ p ∈ s, E.Ord p ∧ E.disc p ≤ T^2) :
    (∏ p ∈ s, (p:ℤ)) ∣ ∏ d ∈ Icc 1 (T^2), C.value d := by
  refine prod_dvd_of_coprime ?_ ?_
  · intro i hi j hj hij
    exact ((Nat.coprime_primes (hs i hi).1.1.1 (hs j hj).1.1.1).mpr hij).isCoprime
  · intro p hp
    obtain ⟨d,f,hd,hf,he,ht⟩ := C.lift p (hs p hp).1
    have hu : d ∈ Icc 1 (T^2) := mem_Icc.mpr ⟨hd,by
      apply le_trans _ (hs p hp).2
      rw [he]
      exact Nat.le_mul_of_pos_right d (pow_pos hf _)⟩
    exact ht.trans (dvd_prod_of_mem C.value hu)

/-- Charge each prime once to the product over actual orders. -/
theorem Points.logs (C : Points E) (T : ℕ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, E.Ord p ∧ E.disc p ≤ T^2) :
    (∑ p ∈ s, log (p:ℝ)) ≤ 6*C.cost*T^3*(1 + log T) := by
  have h0 (p : ℕ) (hp : p ∈ s) : (p:ℤ) ≠ 0 := by exact_mod_cast (hs p hp).1.1.1.ne_zero
  have h1 (j : ℕ) (hj : j ∈ Icc 1 (T^2)) := C.nonzero (mem_Icc.mp hj).1
  have hn := log_dvd (prod_ne_zero_iff.mpr h0) (prod_ne_zero_iff.mpr h1) (C.dvd hs)
  rw [Int.cast_prod,Int.cast_prod,Finset.abs_prod,Finset.abs_prod,
      Real.log_prod _ _ (fun p hp => abs_ne_zero.mpr (by exact_mod_cast h0 p hp)),
      Real.log_prod _ _ (fun j hj => abs_ne_zero.mpr (by exact_mod_cast h1 j hj))] at hn
  simp only [Int.cast_natCast,Real.log_abs] at hn
  refine hn.trans ((sum_le_sum fun j hj => ?_).trans (C.total T))
  rw [← Real.log_abs]
  exact C.entry hj

end CM

end Degree
