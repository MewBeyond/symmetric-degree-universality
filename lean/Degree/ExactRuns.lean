import Degree.Gate

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Random

variable {J : Finset Line} {e : ℕ} {β ε : ℝ}

lemma exact_runs {f : Dials → ℝ} {g : ℕ → ℝ}
    (h : ∀ (c : ℝ) (n : ℕ), OnRuns J β e (fun i => gate ε c n (g i))
      (∫ z, gate ε c n (f z) ∂law))
    (hm : AEMeasurable f law) (hn : ∀ᵐ z ∂law, f z ≠ ε) :
    OnRuns J β e (fun i => if g i < ε then 1 else 0) (law.real {z | f z < ε}) := by
  intro δ hd
  have hp := half_pos hd
  obtain ⟨n,h0,h1⟩ := (((Metric.tendsto_nhds.mp (speed hm hn 0)) _ hp).and
    ((Metric.tendsto_nhds.mp (speed hm hn 1)) _ hp)).exists
  rw [Real.dist_eq,abs_lt] at h0 h1
  filter_upwards [h 0 n _ hp,h 1 n _ hp] with H hH hH'
  intro N l hr
  have ha := (abs_le.mp (hH hr)).1
  have hb := (abs_le.mp (hH' hr)).2
  have hh := Nat.cast_nonneg (α:=ℝ) H
  have ha' := mul_le_mul_of_nonneg_left h0.1.le hh
  have hb' := mul_le_mul_of_nonneg_left h1.2.le hh
  rw [abs_le]
  constructor
  · have hs := sum_le_sum (s:=range H) (fun i _ =>
      (gate_bracket ε n (g (step e l i))).1)
    linarith
  · have hs := sum_le_sum (s:=range H) (fun i _ =>
      (gate_bracket ε n (g (step e l i))).2)
    linarith

namespace Arena
variable {A : Arena} {E : Curve} {J I : Finset Line} {e : ℕ} {α β ε : ℝ}
  (B : I → A.Channel E J e) {v : A.Vectors I}

def chance (v : A.Vectors I) (ε : ℝ) :=
  law.real {z | deviation B v (A.model E J e z) < ε}

lemma deviation_ae (m : MassInv E) (Γ : A.Rims α) (hs : 5/6 < Γ.σ)
    (v : A.Vectors I) :
    AEMeasurable (fun z => deviation B v (A.model E J e z)) law := by
  have hd := (deviation_lip B v).continuous
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun k =>
    (hd.comp (A.preview_dep E J e k).cont).aemeasurable) ?_
  exact (regular_full Γ m (by linarith) J e).mono fun _ hz =>
    hd.continuousAt.tendsto.comp (preview_limit Γ hs hz)

theorem chance_runs (h : SmoothPrime E) (C : CM.Points E) (r : WindowRate β)
    (ha : leftEdge β < A.K.lo) (hi : I.Nonempty) (hv : ∀ i, A.reflect (v i) = v i)
    (ε : ℝ) :
    OnRuns J β e (fun n => if deviation B v (A.centered E J n) < ε then 1 else 0)
      (chance B v ε) := by
  obtain ⟨Γ⟩ := rims_exist ha
  have hs := r.edge_lo.trans_lt Γ.margin
  apply exact_runs _ (deviation_ae B (h.mass C) Γ hs v)
    (diffuse_tuple B (h.spike) (h.mass C) Γ hs hi hv ε)
  intro c n
  exact empirical h C r ha e ((gate_lip ε c n).comp (deviation_lip B v))
    (fun x => gate_bound ε c n _)

end Arena

end Degree
