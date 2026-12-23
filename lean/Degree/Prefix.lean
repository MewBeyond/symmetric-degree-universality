import Degree.Head

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma prefix_band (E : Curve) (d k : ℕ) (s : ℂ) :
    ∑ b ∈ range k, ordinary E b d s =
    ∑ p ∈ band E 0 (limitAt k),
      (cutoff k p:ℂ) * ((charE d (E.θ p):ℂ) * atom p s) := by
  rw [ord_to_cutoff,band,show Ico 0 (limitAt k) = range (limitAt k) by
    ext p;simp,sum_filter]
  exact sum_congr rfl (fun p _ => by
    by_cases ho : E.Ord p <;> simp [ordWave,ho,mul_comm])

namespace Arena
variable {A : Arena} {J : Finset Line} {E : Curve} {d k e l b : ℕ}

lemma prefix_sample (j : J) (h : 0 ≤ j.val.eval (2*l+e)) :
    (∑ r ∈ range k, A.read (ordinary E r (j.val.index (2*l+e)))) =
    A.middle E J e k 0 (limitAt k) (spin E ^ l) j := by
  let d := j.val.index (2*l+e)
  rw [← read_sum (F:=fun r => ordinary E r d) (fun _ _ => A.all_seen (ord_entire _ _ _))]
  simp_rw [prefix_band]
  rw [read_sum (F:=fun p s =>
    (cutoff k p:ℂ) * ((charE d (E.θ p):ℂ) * atom p s))
    (fun p _ => ((A.all_seen (atom_entire p)).mul _).mul _),middle,sum_apply]
  refine sum_congr rfl (fun p hp => ?_)
  have ho := (band_mem.mp hp).2
  have hv := A.all_seen (atom_entire p)
  rw [read_mul (hv.mul _),read_mul hv,Complex.coe_smul,Complex.coe_smul]
  simp only [Pi.smul_apply,beam,Pi.pow_apply,spin,turn_char ho.1.sine.ne' h,basisWave,d]

lemma middle_split (h : b ≤ 2^k) (E : Curve) (A : Arena)
    (J : Finset Line) (e : ℕ) (z : Dials) :
    A.middle E J e k 0 (limitAt k) z =
    A.chosen E J e 0 b z + A.middle E J e k b (limitAt k) z := by
  have hb : b ≤ limitAt k := h.trans (by unfold limitAt;omega)
  rw [middle,band_join (Nat.zero_le b) hb,sum_union band_disjoint,chosen,middle]
  refine congrArg (· + _) (sum_congr rfl fun p hp => ?_)
  rw [cutoff_one ((band_mem.mp hp).1.2.le.trans h),one_smul]

end Arena

end Degree
