import Degree.Cylinder
import Degree.Intermediate

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {P : Finset ℕ} {E : Curve} {f : Dials → ℝ}
  {δ η : ℝ} {I : Type} [Fintype I] {w : I → ℝ} {y : I → Dials}

lemma visit_average (z : Dials) (H : ℕ) :
    (∑ t, w t * visits E H (y t * z) f) =
    ∑ i ∈ range H, ∑ t, w t * f (y t * (spin E ^ i * z)) := by
  unfold visits
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl fun t _ => by rw [mul_left_comm])

theorem visit_lower (hf : Depends P f) (hp : ∀ p ∈ P, E.Ord p)
    (wn : ∀ i, 0 ≤ w i) (wm : ∑ i, w i = 1) (hd : 0 < δ) (y : I → Dials) :
    ∀ᶠ H : ℕ in atTop, ∀ z, ∑ i ∈ range H, ∑ t, w t * f (y t * (spin E ^ i * z)) ≤
      visits E H z f + H * δ := by
  filter_upwards [hf.stable hp hd] with H hh
  intro z
  rw [← visit_average]
  calc
    _ ≤ ∑ t, w t * (visits E H z f + H * δ) := by
      refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (wn t)
      linarith [(abs_le.mp (hh (y t*z) z)).2]
    _ = _ := by rw [← sum_mul,wm,one_mul]

def score {V : Type} [NormedAddCommGroup V] (f : Dials → ℝ)
    (g : Dials → V) (δ : ℝ) (z : Dials) := f z * (δ^2 - ‖g z‖^2)

variable {V : Type} [NormedAddCommGroup V] {g : Dials → V}

lemma score_lower (wm : ∑ i, w i = 1) (z : Dials)
    (hf : ∀ z, 0 ≤ f z) (hfix : ∀ t, f (y t * z) = f z)
    (hm : ∑ t, w t * ‖g (y t * z)‖^2 ≤ δ^2/2) :
    (δ^2/2)*f z ≤ ∑ t, w t * score f g δ (y t * z) := by
  simp_rw [score,hfix,mul_left_comm (w _) (f z),← mul_sum,mul_sub,
    sum_sub_distrib,← sum_mul,wm,one_mul]
  rw [mul_comm _ (f z)]
  exact mul_le_mul_of_nonneg_left (by linarith) (hf z)

theorem lift_score {Q : Finset ℕ} (hd : 0 < δ) (he : 0 < η)
    (hf : Depends P f) (hg : Depends Q g)
    (hp : ∀ p ∈ P ∪ Q, E.Ord p) (hpos : ∀ z, 0 ≤ f z)
    (hn : ∀ᶠ H : ℕ in atTop, ∀ z, H * η ≤ visits E H z f)
    (wn : ∀ i, 0 ≤ w i) (wm : ∑ i, w i = 1)
    (hfix : ∀ z t, f (y t * z) = f z)
    (hm : ∀ z, ∑ t, w t * ‖g (y t * z)‖^2 ≤ δ^2/2) :
    ∀ᶠ H : ℕ in atTop, ∀ z, H * (η * δ^2/4) ≤ visits E H z (score f g δ) := by
  have hs : Depends (P∪Q) (score f g δ) :=
    (hf.pair hg).map (φ:=fun t => t.1 * (δ^2 - ‖t.2‖^2)) (by fun_prop)
  filter_upwards [hn,visit_lower hs hp wn wm (show 0 < η*δ^2/4 by positivity) y] with H hh hl
  intro z
  have ha := (sum_le_sum (s:=range H) (fun i _ =>
    score_lower wm (spin E ^ i * z) hpos (hfix _) (hm _))).trans (hl z)
  rw [← mul_sum] at ha
  have hb := mul_le_mul_of_nonneg_left (hh z) (show 0 ≤ δ^2/2 by positivity)
  unfold visits at *
  linarith

end Degree
