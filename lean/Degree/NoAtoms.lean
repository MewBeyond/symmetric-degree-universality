import Degree.Supporting

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory
namespace Arena.Channel
open Random Boundary
variable {A : Arena} {E : Curve} {J : Finset Line} {e p : ℕ} {z : Dials}
  {α ε : ℝ} {v : A.Space} {B : A.Channel E J e} {S : Set Dials}

lemma sparse (h : ThinSS E) (Γ : A.Rims α) (hs : 5/6 < Γ.σ)
    (hv : A.reflect v = v) (hm : MeasurableSet S)
    (ht : ∀ y ∈ S, y ∈ A.regular E J e ∧ ‖B.L (A.model E J e y) - v‖ = ε) :
    law S = 0 := by
  by_contra hn
  obtain ⟨a,x,hx,hr,hy,ht'⟩ := paired hm (pos_of_ne_zero hn) B.quarter
  obtain ⟨u,C,hu⟩ := one_site h Γ hs hv ht hx hr
  obtain ⟨w,D,hw⟩ := one_site h Γ hs hv ht hy ht'
  apply divergent h u w
  apply Summable.of_norm_bounded_eventually ((penalty_sum Γ hs J).mul_left (|C| + |D|))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop a] with p hp
  rw [Real.norm_of_nonneg (pair_nn _ _ _ _),pairCost]
  have hd := penalty_nn Γ J p
  split
  next ho =>
    have hh := hw _ ho
    rw [B.quarter_shift hp] at hh
    have h1 := u.proj_le p
    have h2 := w.proj_le p
    have hp1 : 0 ≤ u.projection p := abs_nonneg _
    have hp2 : 0 ≤ w.projection p := abs_nonneg _
    calc
      _ ≤ (p:ℝ)⁻¹ * u.projection p * w.projection p *
          (|(B.factor p x).re| + |(B.factor p x).im|) :=
        le_mul_of_one_le_right (by positivity) (B.substantial_factor ho x)
      _ ≤ (p:ℝ)⁻¹ * w.projection p * |(B.factor p x).re| +
          (p:ℝ)⁻¹ * u.projection p * |(B.factor p x).im| := by
        rw [mul_add,mul_right_comm (p:ℝ)⁻¹ (u.projection p)]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) h1) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (by rw [mul_right_comm]; exact mul_le_of_le_one_right (by positivity) h2)
            (abs_nonneg _))
      _ ≤ _ := by
        rw [add_comm |C|,add_mul]
        exact add_le_add (hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hd))
          ((hu _ ho).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hd))
  next => positivity

end Arena.Channel

open MeasureTheory
namespace Arena.Channel
open Random Boundary
variable {A : Arena} {E : Curve} {J : Finset Line} {e p : ℕ} {z : Dials}
  {α ε : ℝ} {v : A.Space} {B : A.Channel E J e} {S : Set Dials}

/-- Every sphere about a real-symmetric target has measure zero,
including the sphere of radius zero. -/
theorem diffuse (B : A.Channel E J e) (h : ThinSS E) (m : MassInv E)
    (Γ : A.Rims α) (hs : 5/6 < Γ.σ) (hv : A.reflect v = v) (ε : ℝ) :
    ∀ᵐ y ∂law, ‖B.L (A.model E J e y) - v‖ ≠ ε := by
  let f (k : ℕ) (y : Dials) := ‖B.L (A.preview E J e k y) - v‖
  have hm (k) : Measurable (f k) :=
    ((B.L.continuous.comp (A.preview_dep E J e k).cont).sub continuous_const).norm.measurable
  let U := A.regular E J e ∩ {y | Tendsto (fun k => f k y) atTop (𝓝 ε)}
  have hu : MeasurableSet U := (A.regular_meas E J e).inter (measurableSet_tendsto _ hm)
  have hv' (y) (hy : y ∈ A.regular E J e) :
      Tendsto (fun k => f k y) atTop (𝓝 ‖B.L (A.model E J e y)-v‖) :=
    (((B.L.continuous.tendsto _).comp (preview_limit Γ hs hy)).sub tendsto_const_nhds).norm
  have hx := sparse h Γ hs hv hu (ε:=ε) (B:=B) (fun y hy =>
    ⟨hy.1,tendsto_nhds_unique (hv' y hy.1) hy.2⟩)
  have hg : ∀ᵐ y ∂law, y ∉ U := ae_iff.mpr (by simpa using hx)
  filter_upwards [hg,regular_full Γ m (by linarith) J e] with y hy hy' he
  exact hy ⟨hy',he ▸ hv' y hy'⟩

end Arena.Channel

end Degree
