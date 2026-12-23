import Degree.Arena

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {A : Arena} {f g : ℂ → ℂ}

lemma read_germ (hf : A.visible f) (h : ∀ z ∈ A.region, f =ᶠ[𝓝 z] g) :
    A.read f = A.read g := by
  refine Prod.ext (Panel.view_congr hf.1.continuousOn
    (fun z hz => (h _ (Or.inl hz)).eq_of_nhds)) ?_
  exact funext fun i => (h _ (Or.inr ⟨i.1.val,i.1.property,rfl⟩)).iteratedDeriv_eq _

lemma read_add (hf : A.visible f) (hg : A.visible g) :
    A.read (fun z => f z + g z) = A.read f + A.read g := by
  refine Prod.ext (Panel.view_add hf.1.continuousOn hg.1.continuousOn) ?_
  exact funext fun i => iteratedDeriv_add ((hf.2 _ i.1.property).contDiffAt)
    ((hg.2 _ i.1.property).contDiffAt)

lemma read_sub (hf : A.visible f) (hg : A.visible g) :
    A.read (fun z => f z - g z) = A.read f - A.read g := by
  refine Prod.ext (Panel.view_sub hf.1.continuousOn hg.1.continuousOn) ?_
  exact funext fun i => iteratedDeriv_sub ((hf.2 _ i.1.property).contDiffAt)
    ((hg.2 _ i.1.property).contDiffAt)

lemma read_mul (hf : A.visible f) (c : ℂ) :
    A.read (fun z => c * f z) = c • A.read f := by
  refine Prod.ext (Panel.view_mul hf.1.continuousOn c) ?_
  exact funext fun i => iteratedDeriv_const_mul ((hf.2 _ i.1.property).contDiffAt) _

@[simp] lemma read_zero (A : Arena) : A.read (fun _ => 0) = 0 := by
  simpa only [zero_mul,zero_smul] using
    read_mul (A.all_seen (differentiable_const 0)) 0

lemma read_sum {ι : Type} {u : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ u, A.visible (F i)) :
    A.read (fun z => ∑ i ∈ u, F i z) = ∑ i ∈ u, A.read (F i) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have hu := fun j (hj : j ∈ u) => h _ (mem_insert_of_mem hj)
    simp only [sum_insert hi,read_add (h i (mem_insert_self _ _)) (visible.sum hu),ih hu]

lemma legal_read (hf : A.visible f) : A.legal (A.read f) := ⟨_,hf.1,rfl⟩

lemma legal.add {a b : A.Space} (h : A.legal a) (k : A.legal b) :
    A.legal (a+b) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := k
  exact ⟨fun x => f x + g x, hf.add hg,by
    rw [Panel.view_add hf.continuousOn hg.continuousOn,he,hg']; rfl⟩

lemma legal.sub {a b : A.Space} (h : A.legal a) (k : A.legal b) :
    A.legal (a-b) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := k
  exact ⟨fun x => f x - g x, hf.sub hg,by
    rw [Panel.view_sub hf.continuousOn hg.continuousOn,he,hg']; rfl⟩

lemma legal_zero (A : Arena) : A.legal 0 := by
  simpa using (legal_read (A.all_seen (differentiable_const (0:ℂ))))

end Arena

end Degree
