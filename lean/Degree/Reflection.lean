import Degree.Reading
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

def RealGerm (f : ℂ → ℂ) : Prop := ∀ z, f (conj z) = conj (f z)

lemma RealGerm.reflect {f : ℂ → ℂ} (h : RealGerm f) :
    conj ∘ f ∘ conj = f := funext fun z => by simp [h z]

lemma RealGerm.derivative {f : ℂ → ℂ} (h : RealGerm f) : RealGerm (deriv f) := by
  intro z
  by_cases hz : DifferentiableAt ℂ f z
  · have hd := hz.hasDerivAt.conj_conj
    rw [h.reflect] at hd
    exact hd.deriv
  have hn : ¬DifferentiableAt ℂ f (conj z) := by
    intro hd
    have ht := hd.hasDerivAt.conj_conj
    rw [h.reflect,starRingEnd_self_apply] at ht
    exact hz ht.differentiableAt
  rw [deriv_zero_of_not_differentiableAt hz,deriv_zero_of_not_differentiableAt hn,map_zero]

lemma RealGerm.iterated {f : ℂ → ℂ} (h : RealGerm f) (n : ℕ) :
    RealGerm (iteratedDeriv n f) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.derivative

namespace Arena
variable {A : Arena}

def flip (t : A.Tag) : A.Tag :=
  (⟨-t.1.val,A.stable _ t.1.property⟩, t.2)

def reflect (A : Arena) (v : A.Space) : A.Space :=
  (⟨fun s => conj (v.1 ⟨conj s.val,A.K.conj_mem s.property⟩),
    Complex.continuous_conj.comp (v.1.continuous.comp
      ((Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _))⟩,
    fun i => conj (v.2 (flip i)))

lemma reflect_cont (A : Arena) : Continuous A.reflect := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    have hf : Continuous (fun x : A.K.body =>
        (⟨conj x.val,A.K.conj_mem x.property⟩ : A.K.body)) :=
      (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
    exact Complex.continuous_conj.comp ((continuous_fst.comp continuous_fst).eval
      (hf.comp continuous_snd))
  · exact continuous_pi fun i => Complex.continuous_conj.comp
      ((continuous_apply (flip i)).comp continuous_snd)

lemma reflect_add (x y : A.Space) : A.reflect (x+y) = A.reflect x + A.reflect y := by
  refine Prod.ext (ContinuousMap.ext fun s => ?_) (funext fun i => ?_) <;> simp [reflect]

lemma reflect_scale (x : A.Space) (c : ℂ) : A.reflect (c • x) = conj c • A.reflect x := by
  refine Prod.ext (ContinuousMap.ext fun s => ?_) (funext fun i => ?_) <;> simp [reflect]

lemma reflect_read {f : ℂ → ℂ} (hf : A.visible f) (h : RealGerm f) :
    A.reflect (A.read f) = A.read f := by
  refine Prod.ext (ContinuousMap.ext fun s => ?_) (funext fun i => ?_)
  · change conj (A.K.view f ⟨conj s.val,A.K.conj_mem s.property⟩) = A.K.view f s
    rw [Panel.view_at hf.1.continuousOn,Panel.view_at hf.1.continuousOn]
    exact congrFun h.reflect s.val
  · change conj (iteratedDeriv i.2.val f (slot (-i.1.val))) = iteratedDeriv i.2.val f (slot i.1.val)
    rw [show slot (-i.1.val) = conj (slot i.1.val) by simp [slot]]
    exact congrFun (h.iterated _).reflect (slot i.1.val)

end Arena

end Degree
