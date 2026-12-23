import Degree.Normal
import Degree.FirstSplit
import Degree.TileCost

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

variable {E : Curve} {d : ℕ}
def primary (E : Curve) (d : ℕ) (s : ℂ) := ∑' k, first E k d s

theorem SmoothPrime.normal (h : SmoothPrime E) (hd : 0 < d) :
    Normal (1/2) (fun k => first E k d) := by
  intro σ R hs hr
  obtain ⟨C,hc,hb⟩ := h _ hr
  refine ⟨_, (dy_summable (show 1/2-σ < 0 by linarith) 1).mul_left
    (C * dim d * height d), ?_⟩
  intro k z hz hrz
  refine (hb _ hd _ _ hrz).trans ?_
  have := dim_pos d
  have := height_pos d
  have := lc_pos k
  rw [pow_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (dy_mono _ (by linarith)) (by positivity)

theorem ThinSS.normal (h : ThinSS E) : Normal (3/4) (spikeSum E) := by
  obtain ⟨B,_,hb⟩ := h
  intro σ R hs _
  refine ⟨_, (dy_summable (show 3/4-σ < 0 by linarith) 2).mul_left B, ?_⟩
  intro k z hz _
  refine (spike_bound (by linarith) hz E k).trans
    ((mul_le_mul_of_nonneg_right (hb k) (dy_pos _ _).le).trans ?_)
  rw [mul_assoc,dy_mul,sub_eq_add_neg,mul_assoc]

lemma first_entire (E : Curve) (k d : ℕ) : Differentiable ℂ (first E k d) :=
  Differentiable.fun_sum (fun p _ =>
    (differentiable_const _ |>.mul (atom_entire p)).mul (differentiable_const _))

lemma ord_entire (E : Curve) (k d : ℕ) : Differentiable ℂ (ordinary E k d) :=
  Differentiable.fun_sum (fun p _ =>
    (differentiable_const _ |>.mul (atom_entire p)).mul (differentiable_const _))

theorem SmoothPrime.hol (h : SmoothPrime E) (hd : 0 < d) :
    DifferentiableOn ℂ (primary E d) (half (1/2)) :=
  (h.normal hd).hol (fun k => (first_entire _ k _).differentiableOn)

theorem ThinSS.hol (h : ThinSS E) :
    DifferentiableOn ℂ (fun z => ∑' k, spikeSum E k z) (half (3/4)) :=
  h.normal.hol (fun _ => (Differentiable.fun_sum (fun p _ =>
    (differentiable_const _ |>.mul (atom_entire p)))).differentiableOn)

lemma SmoothPrime.ord_sum (h : SmoothPrime E) (hd : 0 < d) {s : ℂ} (hs : 3/4 < s.re) :
    Summable (fun k => ordinary E k d s) := by
  refine (((h.normal hd).sum (show 1/2 < s.re by linarith)).sub
    ((h.spike.normal.sum hs).mul_left ((-1:ℂ)^d))).congr ?_
  intro k
  simp [first_split]

lemma SmoothPrime.split (h : SmoothPrime E) (hd : 0 < d) {s : ℂ} (hs : 3/4 < s.re) :
    primary E d s = (∑' k, ordinary E k d s) + (-1:ℂ)^d * ∑' k, spikeSum E k s := by
  unfold primary
  simp only [first_split]
  rw [(h.ord_sum hd hs).tsum_add ((h.spike.normal.sum hs).mul_left ((-1:ℂ)^d)),
    tsum_mul_left]

end Degree
