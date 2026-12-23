import Degree.Panel

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Panel

variable (K : Panel)

def zone (c : ℝ) := K.door ∩ half c

lemma zone_open (c : ℝ) : IsOpen (K.zone c) := K.door_open.inter (open_half _)

lemma zone_mem (c : ℝ) (z : ℂ) : z ∈ K.zone c ↔ z ∈ K.door ∧ c < z.re := Iff.rfl

lemma way_in {c : ℝ} (hc : c ≤ 1) :
    ((⟨3/2,0⟩ : ℂ) ∈ K.safe ∩ K.zone c) := by
  refine ⟨K.far (by norm_num),?_⟩
  rw [zone_mem,door_mem]
  simp only
  exact ⟨⟨⟨by norm_num,by norm_num⟩,by linarith [K.tall],by linarith [K.tall]⟩,by linarith⟩

lemma passage {c : ℝ} (hc : c ≤ 1) : IsPreconnected (K.safe ∩ K.zone c) := by
  let W := K.zone c
  let A := W ∩ {z : ℂ | 1-K.lo < z.re}
  let B := W ∩ {z : ℂ | K.radius < z.im}
  let C := W ∩ {z : ℂ | z.im < -K.radius}
  let D := W ∩ {z : ℂ | z.re < 1-K.hi}
  have hx : K.safe ∩ K.zone c = A ∪ B ∪ C ∪ D := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_setOf_eq,safe_iff,A,B,C,D,W]
    tauto
  rw [hx]
  have hw : Convex ℝ W := K.door_convex.inter (convex_half _)
  have ha : IsPreconnected A := (hw.inter (convex_halfSpace_re_gt _)).isPreconnected
  have hb : IsPreconnected B := (hw.inter (convex_halfSpace_im_gt _)).isPreconnected
  have hd : IsPreconnected D := (hw.inter (convex_halfSpace_re_lt _)).isPreconnected
  have he : IsPreconnected C := (hw.inter (convex_halfSpace_im_lt _)).isPreconnected
  have hv (x : ℝ) (hx : -K.radius-1 < x) (hy : x < K.radius+1) :
      (⟨3/2,x⟩ : ℂ) ∈ A := by
    refine ⟨⟨?_,show c < 3/2 by linarith⟩,show 1-K.lo < 3/2 by linarith [K.low]⟩
    rw [door_mem]
    exact ⟨⟨by norm_num,by norm_num⟩,hx,hy⟩
  have hu := hv (K.radius+1/2) (by linarith [K.tall]) (by linarith)
  have ht := hv (-K.radius-1/2) (by linarith) (by linarith [K.tall])
  have hab : IsPreconnected (A ∪ B) :=
    ha.union _ hu ⟨hu.1,show K.radius < K.radius+1/2 by linarith⟩ hb
  have habc : IsPreconnected (A ∪ B ∪ C) := hab.union _ (Or.inl ht)
    ⟨ht.1,show -K.radius-1/2 < -K.radius by linarith⟩ he
  rcases Set.eq_empty_or_nonempty D with h|⟨z,hz⟩
  · simpa only [h,Set.union_empty] using habc
  have hz' := hz.1
  change z ∈ K.zone c at hz'
  rw [zone_mem,door_mem] at hz'
  let v : ℂ := ⟨z.re,K.radius+1/2⟩
  have h1 : v ∈ W :=
    ⟨⟨hz'.1.1,show -K.radius-1 < K.radius+1/2 by linarith [K.tall],
      show K.radius+1/2 < K.radius+1 by linarith⟩,hz'.2⟩
  exact habc.union v (Or.inl (Or.inr ⟨h1,show K.radius < K.radius+1/2 by linarith⟩))
    ⟨h1,hz.2⟩ hd

end Panel

end Degree
