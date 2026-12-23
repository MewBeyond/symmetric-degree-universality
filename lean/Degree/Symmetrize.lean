import Degree.Reflection
import Degree.Annihilator
import Mathlib.Analysis.RCLike.Extend

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena
variable {A : Arena} {J : Finset Line}

abbrev Vectors (A : Arena) (J : Finset Line) := J → A.Space
abbrev Test (A : Arena) (J : Finset Line) := A.Vectors J →L[ℝ] ℝ

def aim (A : Arena) (v : A.Space) : Prop := A.legal v ∧ A.reflect v = v

lemma aim_read {f : ℂ → ℂ} (hf : A.visible f) (h : RealGerm f) : A.aim (A.read f) :=
  ⟨legal_read hf,reflect_read hf h⟩

lemma aim_zero (A : Arena) : A.aim 0 := by
  simpa using A.aim_read (A.all_seen (differentiable_const 0))
    (show RealGerm (fun _ => 0) by intro z; simp)

lemma aim.add {x y : A.Space} (hx : A.aim x) (hy : A.aim y) : A.aim (x+y) :=
  ⟨hx.1.add hy.1, by rw [reflect_add,hx.2,hy.2]⟩

lemma aim.sub {x y : A.Space} (hx : A.aim x) (hy : A.aim y) : A.aim (x-y) := by
  refine ⟨hx.1.sub hy.1,?_⟩
  have h := reflect_add (x-y) y
  rw [sub_add_cancel,hx.2,hy.2] at h
  exact (sub_eq_iff_eq_add.mpr h).symm

def part (L : A.Test J) (j : J) : A.Space →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.single ℝ (fun _ : J => A.Space) j)

def extend (μ : A.Space →L[ℝ] ℝ) : A.Obs :=
  ContinuousLinearMap.extendTo𝕜 (𝕜:=ℂ) (F:=A.Space) μ

def polar (μ : A.Space →L[ℝ] ℝ) : A.Obs where
  toFun x := (extend μ x + conj (extend μ (A.reflect x))) / 2
  map_add' x y := by rw [reflect_add,map_add,map_add,map_add]; ring
  map_smul' c x := by
    rw [reflect_scale,map_smul,map_smul,RingHom.id_apply]
    simp only [smul_eq_mul,map_mul,starRingEnd_self_apply]
    ring
  cont := by
    have := A.reflect_cont
    fun_prop

lemma polar_agree (μ : A.Space →L[ℝ] ℝ) {x : A.Space} (hx : A.reflect x = x) :
    polar μ x = (μ x:ℂ) := by
  change (extend μ x + conj (extend μ (A.reflect x))) / 2 = _
  rw [hx,Complex.add_conj]
  have he : (extend μ x).re = μ x := by
    unfold extend
    rw [ContinuousLinearMap.extendTo𝕜_apply]
    simp
    rfl
  rw [he]
  push_cast
  ring

lemma parts (L : A.Test J) (v : A.Vectors J) :
    L v = ∑ j, part L j (v j) := by
  have he : v = ∑ j, Pi.single j (v j) := by
    ext1 i
    rw [sum_apply]
    exact (Fintype.sum_pi_single i v).symm
  exact (congrArg L he).trans (map_sum _ _ _)

end Arena

end Degree
