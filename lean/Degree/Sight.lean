import Degree.DialChange
import Degree.DoubleWave

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma atom_jet (p n : ℕ) (s : ℂ) :
    iteratedDeriv n (atom p) s = ((-Real.log p:ℝ):ℂ)^n * atom p s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv n (atom p) = _ from funext ih,
      ((atom_deriv p s).const_mul _).deriv,pow_succ,Complex.ofReal_neg,mul_assoc]

namespace Arena

/-- A scalar evaluation on the rectangle or among the recorded derivatives. -/
structure Sight (A : Arena) where
  point : ℂ
  order : ℕ
  value : A.Obs
  bound : ∀ v, ‖value v‖ ≤ ‖v‖
  left : point.re ≤ 1
  atom_eq : ∀ p, value (A.basisWave p) = ((-Real.log p:ℝ):ℂ)^order * atom p point
  real : ∀ v, A.reflect v = v → point.im = 0 → conj (value v) = value v

open ContinuousLinearMap

def glass (A : Arena) (s : A.K.body) : A.Sight where
  point := s.val
  order := 0
  value := (ContinuousMap.evalCLM ℂ s).comp (fst ℂ _ _)
  bound v := (v.1.norm_coe_le_norm s).trans (le_max_left _ _)
  left := le_trans s.property.1.2 A.K.high.le
  atom_eq p := by
    change A.K.view (atom p) s = _
    simp [Panel.view_at (atom_entire p).continuous.continuousOn]
  real v hv ht := by
    have hc : (⟨conj s.val,A.K.conj_mem s.property⟩ : A.K.body) = s :=
      Subtype.ext (Complex.conj_eq_iff_im.mpr ht)
    have h := congrArg (fun y : A.Space => y.1 s) hv
    change conj (v.1 ⟨conj s.val,_⟩) = _ at h
    rw [hc] at h
    exact h

def gauge (A : Arena) (i : A.Tag) : A.Sight where
  point := slot i.1.val
  order := i.2.val
  value := (proj i).comp (snd ℂ _ _)
  bound v := (norm_le_pi_norm v.2 i).trans (le_max_right _ _)
  left := (slot_re _).le
  atom_eq p := atom_jet _ _ _
  real v hv ht := by
    rw [slot_im] at ht
    have hi : flip i = i := Prod.ext (Subtype.ext (by simp [flip,ht])) rfl
    have h := congrArg (fun y : A.Space => y.2 i) hv
    change conj (v.2 (flip i)) = _ at h
    rw [hi] at h
    exact h

end Arena

end Degree
