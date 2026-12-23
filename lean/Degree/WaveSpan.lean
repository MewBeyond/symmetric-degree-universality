import Degree.Torus

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Rotation

variable {P : Type} [Fintype P]

def waves (P : Type) [Fintype P] : Submodule ℂ C(Board P,ℂ) :=
  Submodule.span ℂ (Set.range mode)

lemma mode_mem (n : P → ℤ) : mode n ∈ waves P := Submodule.subset_span ⟨_,rfl⟩

lemma waves_star {f : C(Board P,ℂ)} (hf : f ∈ waves P) : star f ∈ waves P := by
  unfold waves at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n,rfl⟩ := hf
    rw [← mode_neg]
    exact mode_mem _
  | zero => simp
  | add f g _ _ ih jh => rw [star_add];exact (waves P).add_mem ih jh
  | smul c f _ ih => rw [star_smul];exact (waves P).smul_mem _ ih

lemma waves_mul {f g : C(Board P,ℂ)} (hf : f ∈ waves P) (hg : g ∈ waves P) :
    f*g ∈ waves P := by
  unfold waves at hf hg
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨n,rfl⟩ := hf
    obtain ⟨m,rfl⟩ := hg
    rw [← mode_add]
    exact mode_mem _
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact (waves P).add_mem h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact (waves P).add_mem h k
  | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact (waves P).smul_mem _ h
  | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact (waves P).smul_mem _ h

def trig (P : Type) [Fintype P] : StarSubalgebra ℂ C(Board P,ℂ) where
  carrier := waves P
  zero_mem' := (waves P).zero_mem
  one_mem' := (mode_zero (P:=P)) ▸ mode_mem (0 : P → ℤ)
  add_mem' := (waves P).add_mem
  mul_mem' := waves_mul
  star_mem' := waves_star
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one,← mode_zero]
    exact (waves P).smul_mem c (mode_mem _)

lemma separates (P : Type) [Fintype P] : (trig P).SeparatesPoints := by
  intro x y hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨_,⟨_,mode_mem (fun j => if j = i then 1 else 0),rfl⟩,?_⟩
  simp only [mode_coord]
  exact fun h => hi (Subtype.ext h)

theorem approx (f : C(Board P,ℂ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ g ∈ waves P, ∀ z, ‖f z - g z‖ < δ := by
  have hc := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (trig P) (separates P)
  have hf : f ∈ closure (trig P : Set C(Board P,ℂ)) := by
    change f ∈ (trig P).topologicalClosure
    rw [hc]
    exact StarSubalgebra.mem_top
  obtain ⟨g,hg,hg'⟩ := Metric.mem_closure_iff.mp hf δ hd
  rw [dist_eq_norm] at hg'
  exact ⟨g,hg,fun z => lt_of_le_of_lt ((f-g).norm_coe_le_norm z) hg'⟩

end Rotation

end Degree
