import Degree.Affine

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {J : Finset Line}

lemma neighbor_cases (x : J → ℂ) (i : J) (k : ℤ) :
    neighbor x i k = 0 ∨ ∃ j : J, lag i j = k ∧ neighbor x i k = x j := by
  unfold neighbor
  rcases ((path i).filter fun j => lag i j = k).eq_empty_or_nonempty with h|⟨j,hj⟩
  · exact Or.inl (by rw [h,sum_empty])
  obtain ⟨hp,he⟩ := mem_filter.mp hj
  refine Or.inr ⟨j,he,sum_eq_single_of_mem j hj (fun l hl hn => ?_)⟩
  obtain ⟨hlp,hel⟩ := mem_filter.mp hl
  exact (hn (lag_unique hlp hp (hel.trans he.symm))).elim

/-- A leftmost maximum argument works with gaps and isolated vertices. -/
lemma path_null {x : J → ℂ} (h : ∀ i, row x i = 0) (i : J) : x i = 0 := by
  by_contra hx
  obtain ⟨m,_,hm⟩ := univ.exists_max_image (fun j => ‖x j‖) ⟨i,mem_univ _⟩
  let T := univ.filter (fun j => ‖x j‖ = ‖x m‖)
  have ht : T.Nonempty := ⟨m,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨j,hj,hmin⟩ := T.exists_min_image (fun j => j.val.b) ht
  have he := (mem_filter.mp hj).2
  have hp : 0 < ‖x j‖ := (norm_pos_iff.mpr hx).trans_le
    ((hm i (mem_univ _)).trans_eq he.symm)
  have hall (l : J) : ‖x l‖ ≤ ‖x j‖ := (hm l (mem_univ _)).trans_eq he.symm
  have hl : ‖neighbor x j (-1)‖ < ‖x j‖ := by
    rcases neighbor_cases x j (-1) with hn|⟨l,hg,hn⟩
    · rwa [hn,norm_zero]
    rw [hn]
    apply lt_of_le_of_ne (hall l)
    intro hh
    have hh' := hmin l (mem_filter.mpr ⟨mem_univ _,hh.trans he⟩)
    unfold lag at hg
    omega
  have hr : ‖neighbor x j 1‖ ≤ ‖x j‖ := by
    rcases neighbor_cases x j 1 with hn|⟨l,_,hn⟩
    · rw [hn,norm_zero]; exact hp.le
    rw [hn]; exact hall l
  have hk := h j
  rw [row_formula,sub_eq_zero] at hk
  have hh := congrArg norm hk
  rw [norm_div,Complex.norm_ofNat] at hh
  linarith [norm_add_le (neighbor x j (-1)) (neighbor x j 1)]

def pathMap (J : Finset Line) : (J → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun := row
  map_add' := fun x y => funext fun i => by simp [row,mul_add,sum_add_distrib]
  map_smul' := fun a x => funext fun i => by
    simp only [row,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem path_invertible (J : Finset Line) : Function.Bijective (pathMap J) := by
  have hi : Function.Injective (pathMap J) := by
    intro x y h
    have he : pathMap J (x-y) = 0 := by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp (funext (path_null (x:=x-y) (fun i => congrFun he i)))
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

end Degree
