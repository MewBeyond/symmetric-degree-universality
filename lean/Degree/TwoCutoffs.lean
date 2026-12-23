import Degree.Decomposition

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {A : Arena} {J : Finset Line} {E : Curve} {F : Completion}
  {k e l N H : ℕ} {β δ ε : ℝ} {v : A.Vectors J} {Γ : A.Rims (leftEdge β)}

def near (A : Arena) (E : Curve) {J : Finset Line} (v : A.Vectors J) (ε : ℝ) (n : ℕ) :=
  ‖A.centered E J n - v‖ < ε

lemma small_add {V : Type} [NormedAddCommGroup V] {a b c d u : V}
    (ha : ‖a-u‖ < 2*δ) (hb : ‖b‖ < δ) (hc : ‖c‖ < δ) (hd : ‖d‖ ≤ δ) :
    ‖a+b+c+d-u‖ < 5*δ := by
  rw [show a+b+c+d-u = a-u+b+c+d by abel]
  linarith [norm_add_le (a-u) b,norm_add_le (a-u+b) c,norm_add_le (a-u+b+c) d]

lemma Head.hit (D : Head Γ E v e δ) (hd : 0 < δ) (h : SmoothPrime E)
    (ha : 5/6 < A.K.lo) (hk : D.b ≤ 2^k) (R : Run J β N H l e) (i : ℕ)
    (hf : 0 < D.f (spin E ^ i * spin E ^ l))
    (hm : ‖A.middle E J e k D.b (limitAt k) (spin E ^ i * spin E ^ l)‖ < δ)
    (ht : ‖A.farPart E J k (step e l i)‖ < δ) :
    A.near E v (5*δ) (step e l i) := by
  rw [mul_comm,← pow_add] at hf hm
  have hp (j : J) := Line.step_pos (R.start j) i
  rw [near,step,decompose h ha hp hk D.U]
  exact small_add (D.close _ hf) hm ht (D.higher hd _)

/-- The second cutoff is chosen after the mass of the head has been fixed.
The Weyl threshold may depend on this second cutoff. -/
theorem two_cutoffs (D : Head Γ E v e δ) (hd : 0 < δ) (s : SmoothPrime E)
    (C : CM.Points E) (r : WindowRate β) (ha : leftEdge β < A.K.lo) :
    ∀ᶠ H : ℕ in atTop, ∀ {N l}, Run J β N H l e →
      H * (D.η/8) ≤ ((range H).filter (fun i => A.near E v (5*δ) (step e l i))).card := by
  have hp := D.pos
  obtain ⟨k,hk,hf⟩ := ((eventually_ge_atTop (2*D.b+1)).and
    (far_energy Γ s C r ha J (show 0 < D.η * δ^2/8 by positivity))).exists
  have hb : D.b ≤ 2^k := by have := Nat.lt_two_pow_self (n:=k);omega
  have hs := band_score hd D.pos D.cylinders D.nn D.lower D.small e k (limitAt k)
  filter_upwards [hs] with H hH
  intro N l R
  refine count_score (z:=spin E ^ l) hd D.nn D.cap ?_ (hH _) (hf R)
  exact fun i _ => D.hit hd s (r.edge_lo.trans_lt ha) hb R i

theorem uniform_run (g : ClassicalData E F) (h : P3 F) (m : MellinInput) (C : CM.Points E)
    (r : WindowRate β) (ha : leftEdge β < A.K.lo)
    (hv : A.admissible v) (e : ℕ) (he : 0 < ε) :
    ∃ c > (0:ℝ), ∀ᶠ H : ℕ in atTop, ∀ {N l}, Run J β N H l e →
      H * c ≤ ((range H).filter (fun i => A.near E v ε (step e l i))).card := by
  obtain ⟨Γ⟩ := rims_exist ha
  have s := smooth_prime g h m
  obtain ⟨D⟩ := fix_head Γ g h s C r ha hv e (show 0 < ε/5 by positivity)
  have ht := two_cutoffs D (by positivity) s C r ha
  rw [show 5*(ε/5)=ε by ring] at ht
  exact ⟨D.η/8,div_pos D.pos (by norm_num),ht⟩

end Arena

end Degree
