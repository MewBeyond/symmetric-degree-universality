import Degree.LogCell

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real
lemma full_normal (E : Curve) (d : ℕ) : Normal (1/2) (fullCell E d) :=
  fun _ _ h _ => ⟨_,(weak_sum h).mul_left (dim d),
    fun u _ hs _ => full_cost E d (by linarith) hs u⟩

lemma drift_normal (E : Curve) : Normal (1/2) (driftCell E) :=
  fun _ _ h _ => ⟨_,weak_sum h,fun u _ hs _ => drift_cost E (by linarith) hs u⟩

lemma odd_normal (E : Curve) : Normal (1/2) (oddCell E) :=
  fun _ _ h _ => ⟨_,weak_sum h,fun u _ hs _ => odd_cost E (by linarith) hs u⟩

lemma ord_normal (E : Curve) (d : ℕ) : Normal (5/6) (ordCell E d) :=
  fun _ _ h _ => ⟨_,strong_sum h,fun u _ hs _ => ord_cost E d h hs u⟩

lemma cell_identity (E : Curve) (d : ℕ) (u : Pair) (s : ℂ) :
    fullCell E d u s = ordCell E d u s + (-1:ℂ)^d * oddCell E u s +
      (dim d:ℂ) * driftCell E u s := by
  unfold fullCell ordCell oddCell driftCell tailChar
  by_cases h : E.Good u.1
  · by_cases h' : E.tr u.1 = 0
    · have hp : E.SS u.1 := ⟨h,h'⟩
      rw [hp.character]
      by_cases hev : Even (u.2+2) <;> simp [h,h',Curve.Ord,hp,hev]
    · simp [h,h',Curve.SS,Curve.Ord]
  · simp [h,Curve.SS,Curve.Ord]

def drift (E : Curve) (s : ℂ) := ∑' u, driftCell E u s

lemma drift_hol (E : Curve) : DifferentiableOn ℂ (drift E) (half (1/2)) := by
  refine (drift_normal E).hol (fun u => ?_)
  unfold driftCell
  by_cases h : E.SS u.1 ∧ Even (u.2+2)
  · simpa only [if_pos h] using (cell_entire u).differentiableOn (s:=half (1/2))
  · simp only [if_neg h]
    exact differentiableOn_const _

theorem cell_series (E : Curve) (d : ℕ) {s : ℂ} (hs : 5/6 < s.re) :
    (∑' u, fullCell E d u s) = (∑' u, ordCell E d u s) +
      (-1:ℂ)^d * (∑' u, oddCell E u s) + (dim d:ℂ)*drift E s := by
  have h := (ord_normal E d).sum hs
  have hs' : 1/2 < s.re := by linarith
  have ho := ((odd_normal E).sum hs').mul_left ((-1:ℂ)^d)
  have hb := ((drift_normal E).sum hs').mul_left (dim d:ℂ)
  simp only [cell_identity,(h.add ho).tsum_add hb,h.tsum_add ho,tsum_mul_left,drift]

end Degree
