import Degree.Channel

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena.Channel
open Random Boundary
variable {A : Arena} {E : Curve} {J : Finset Line} {e p : ℕ} {z : Dials}
  {α ε : ℝ} {v : A.Space} {B : A.Channel E J e} {S : Set Dials}

lemma supporting (Γ : A.Rims α) (hs : 5/6 < Γ.σ)
    (hz : z ∈ A.regular E J e)
    {g : A.Space →L[ℝ] ℝ} (hg : g (B.L (A.model E J e z) - v) = ε)
    (hsmall : ∀ x, |g x| ≤ ‖x‖) (ho : E.Ord p) {t : ℝ}
    (hr : adjust p t * z ∈ A.regular E J e)
    (hb : ‖B.L (A.model E J e (adjust p t * z)) - v‖ = ε) :
    flick (B.factor p z) B.a (g (A.basisWave p)) t -
      flick (B.factor p z) B.a (g (A.basisWave p)) 0 ≤
      |t| * (‖B.L‖ * penalty Γ J p) := by
  let x := A.model E J e (adjust p t * z)
  let y := A.model E J e z
  let i := A.beam E J e p (Circle.exp t * z p)
  let j := A.beam E J e p (z p)
  have h : ‖(x-y)-(i-j)‖ ≤ |t| * penalty Γ J p := model_change Γ hs ho hz hr
  have hd := ((hsmall (B.L ((x-y)-(i-j)))).trans (B.L.le_opNorm _)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [mul_left_comm ‖B.L‖] at hd
  simp only [map_sub] at hd
  have hl : g (B.L x - v) ≤ ε :=
    (le_abs_self _).trans ((hsmall _).trans hb.le)
  change g (B.L y - v) = ε at hg
  rw [map_sub] at hg hl
  rw [← B.flick_eq g ho,← B.flick_eq g ho z 0,Circle.exp_zero,one_mul]
  change g (B.L i) - g (B.L j) ≤ _
  linarith [(abs_le.mp hd).1]

end Arena.Channel

namespace Arena.Channel
open Random Boundary
variable {A : Arena} {E : Curve} {J : Finset Line} {e p : ℕ} {z : Dials}
  {α ε : ℝ} {v : A.Space} {B : A.Channel E J e} {S : Set Dials}

lemma one_site (h : ThinSS E) (Γ : A.Rims α) (hs : 5/6 < Γ.σ)
    (hv : A.reflect v = v)
    (ht : ∀ y ∈ S, y ∈ A.regular E J e ∧ ‖B.L (A.model E J e y) - v‖ = ε)
    (hz : z ∈ S) (hr : returns S z) :
    ∃ (u : Direction) (C : ℝ), ∀ p : ℕ, E.Ord p →
      ((p:ℝ)⁻¹ * u.projection p) * |(B.factor p z).im| ≤ C * penalty Γ J p := by
  obtain ⟨hz',he⟩ := ht _ hz
  obtain ⟨u,g,c,hc,hg,hb,hi⟩ := norming (reflect_sub
    (B.symmetry _ (model_reflect h Γ hs hz')) hv)
  rw [he] at hg
  refine ⟨u,‖B.L‖/c,fun p ho => ?_⟩
  have ht' (t : ℝ) (hh : adjust p t * z ∈ S) :=
    supporting Γ hs hz' hg hb ho (ht _ hh).1 (ht _ hh).2
  have hd := squeeze_slope (flick_deriv (B.factor p z) B.a (g (A.basisWave p)))
    ((hr p).1.mono (fun _ h' => ht' _ h')) ((hr p).2.mono (fun _ h' => ht' _ h'))
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ B.a)] at hd
  have ha : 1 ≤ (B.a:ℝ) := by exact_mod_cast B.pos
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  calc
    _ = (|(B.factor p z).im| * 1) * (c * (p:ℝ)⁻¹ * u.projection p) := by ring
    _ ≤ _ := by
      have hn : 0 ≤ u.projection p := abs_nonneg _
      apply le_trans _ hd
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (hi p ho.1.1)
        (by positivity) (by positivity)

end Arena.Channel

end Degree
