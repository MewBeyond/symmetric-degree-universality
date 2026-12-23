import Degree.Phase

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

variable {J : Finset Line}
def response (e : ℕ) (x : ℝ) (y : J → ℝ) (z : Circle) : ℝ :=
  ∑ j : J, phase j.val e x z * y j

def phasor (i : J) (x : ℝ) (y : J → ℝ) :=
  ∑ j ∈ path i, cis (2*lag i j*x) * (y j:ℂ)

lemma response_zero (e : ℕ) (x : ℝ) (y : J → ℝ) :
    (∑ k ∈ range (gridSize J), response e x y (mesh (gridSize J) k)) = 0 := by
  unfold response
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have hp := phase_zero j e x 1
  simp only [mul_one] at hp
  rw [← sum_mul,hp,zero_mul]

lemma response_mode (e : ℕ) (x : ℝ) (y : J → ℝ) (i : J) :
    (∑ k ∈ range (gridSize J), (response e x y (mesh (gridSize J) k):ℂ) *
      conj ((mesh (gridSize J) k:ℂ)^i.val.a)) =
      offset i.val e x * gridSize J / 2 * phasor i x y := by
  simp only [response,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm,phasor,path,sum_filter,mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  have hd := mesh_extract (grid_lt j) (grid_lt i) (add_pos j.val.pos i.val.pos)
    (pair_lt j i) (offset j.val e x)
  unfold phase
  simp_rw [mul_right_comm _ (y j:ℂ),← sum_mul,hd]
  by_cases he : j.val.a = i.val.a
  · rw [if_pos he,if_pos he,offset_lag e x ((mem_path i j).mpr he)]
    ring
  · rw [if_neg he,if_neg he,zero_mul,mul_zero]

lemma response_bound (e : ℕ) {x : ℝ} (hx : sin x ≠ 0) (y : J → ℝ) {u : ℝ}
    (h : ∀ k ∈ range (gridSize J), response e x y (mesh (gridSize J) k) ≤ u) (i : J) :
    ‖phasor i x y‖ ≤ 2*u := by
  let D := gridSize J
  let r (k : ℕ) := response e x y (mesh D k)
  let w (k : ℕ) : ℂ := conj ((mesh D k:ℂ)^i.val.a)
  have hm : (∑ k ∈ range D, w k) = 0 := by
    unfold w
    rw [← map_sum,mesh_mode i.val.pos (grid_lt i),map_zero]
  have he : (∑ k ∈ range D, (↑(u-r k):ℂ)*w k) =
      -(offset i.val e x * D / 2 * phasor i x y) := by
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,← mul_sum,hm,mul_zero,zero_sub]
    exact congrArg Neg.neg (response_mode _ _ _ _)
  have hv : ‖offset i.val e x * D / 2 * phasor i x y‖ ≤ D * u := by
    rw [← norm_neg,← he]
    calc
      _ ≤ ∑ k ∈ range D, (u-r k) := by
        refine norm_sum_le_of_le _ fun k hk => ?_
        rw [norm_mul,Complex.norm_real,norm_of_nonneg (sub_nonneg.mpr (h k hk))]
        simp [w,r,D]
      _ = _ := by
        rw [sum_sub_distrib,response_zero e x y]
        simp [D]
  rw [norm_mul,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,offset,
    norm_mul,norm_cis,mul_one] at hv
  have hd : 0 < (D:ℝ) := by exact_mod_cast grid_pos J
  apply le_of_mul_le_mul_left _ hd
  have hl := mul_le_mul_of_nonneg_right (carrier_ge_one hx) (show 0 ≤ D*‖phasor i x y‖ by positivity)
  linarith

end Degree
