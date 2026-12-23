import Degree.WaveSpan

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

def spin (E : Curve) (p : ℕ) := turn (E.θ p)

namespace Rotation

variable {P : Type} [Fintype P] {a : Board P}

def free (a : Board P) := ∀ n, mode n a = 1 → n = 0

lemma independent {E : Curve} {p : P → ℕ} (hi : Function.Injective p)
    (ho : ∀ i, E.Ord (p i)) : free (fun i => spin E (p i)) := by
  intro n hn
  apply rotation_independent hi ho
  have he : Circle.coeHom (tone n (fun i => spin E (p i))) = 1 := hn
  simp only [tone,map_prod,map_zpow] at he
  exact he

def pathSum (a : Board P) (f : C(Board P,ℂ)) (H : ℕ) (x : Board P) :=
  ∑ i ∈ range H, f (a^i * x)

lemma mode_sum (a : Board P) (n : P → ℤ) (H : ℕ) (x : Board P) :
    pathSum a (mode n) H x = (∑ i ∈ range H, mode n a ^ i) * mode n x := by
  simp only [pathSum,mode_mul,mode_pow,sum_mul]

lemma ripple (h : free a) (n : P → ℤ) :
    ∃ B : ℝ, ∀ H x y, ‖pathSum a (mode n) H x - pathSum a (mode n) H y‖ ≤ B := by
  by_cases hn : n = 0
  · exact ⟨0,fun H x y => by simp [hn,mode_zero,pathSum]⟩
  have hm := mt (h n) hn
  refine ⟨(2 / ‖mode n a - 1‖) * 2, fun H x y => ?_⟩
  rw [mode_sum,mode_sum,← mul_sub,geom_sum_eq hm,norm_mul,norm_div]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (by rw [norm_pow,mode_norm,one_pow,norm_one];norm_num)) (norm_nonneg _)
  · exact (norm_sub_le _ _).trans (by rw [mode_norm,mode_norm];norm_num)

theorem oscillation (h : free a) {f : C(Board P,ℂ)} (hf : f ∈ waves P) :
    ∃ B : ℝ, ∀ H x y, ‖pathSum a f H x - pathSum a f H y‖ ≤ B := by
  unfold waves at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n,rfl⟩ := hf
    exact ripple h n
  | zero => exact ⟨0,by simp [pathSum]⟩
  | add f g _ _ ih jh =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := jh
    refine ⟨b+c, fun H x y => ?_⟩
    simp only [pathSum,ContinuousMap.add_apply,sum_add_distrib]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (hb H x y) (hc H x y))
  | smul c f _ ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨‖c‖*b, fun H x y => ?_⟩
    simp only [pathSum,ContinuousMap.smul_apply,← smul_sum,← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_left (hb H x y) (norm_nonneg _)

end Rotation

end Degree
