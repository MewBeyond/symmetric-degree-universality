import Degree.Run
import Degree.Pool
import Degree.Uniform
import Degree.Accumulation
import Degree.ReadSeries

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {J : Finset Line} {E : Curve} {A : Arena}
  {β : ℝ} {N H e l : ℕ}

def mainVector (A : Arena) (E : Curve) (d : ℕ) :=
  A.read (fun s => ∑' k, ordinary E k d s)

def farPart (A : Arena) (E : Curve) (J : Finset Line) (k n : ℕ) : A.Vectors J :=
  fun j => A.mainVector E (j.val.index n) -
    ∑ b ∈ range k, A.read (ordinary E b (j.val.index n))

theorem series_run (h : SmoothPrime E) (r : WindowRate β) (ha : leftEdge β < A.K.lo)
    (R : Run J β N H l e) (j : J) (i : ℕ) :
    HasSum (fun b => A.read (ordinary E b (j.val.index (step e l i))))
      (A.mainVector E (j.val.index (step e l i))) :=
  read_series (by linarith [r.edge_lo] : 3/4 < A.K.lo)
    (ord_normal_main h (Line.index_pos (Line.step_pos (R.start j) i)))
    (fun b => (ord_entire _ b _).differentiableOn)

theorem run_energy (Γ : A.Rims (leftEdge β)) (h : SmoothPrime E) (C : CM.Points E)
    (r : WindowRate β) (j : J) :
    ∃ D > (0:ℝ), ∀ {N H l e}, Run J β N H l e → ∀ k,
    (∑ i ∈ range H, ‖A.read (ordinary E k (j.val.index (step e l i)))‖^2)
      ≤ H * D * scaleBound β Γ.σ k ^ 2 := by
  obtain ⟨B,hb,hB⟩ := block_rms h C r j.val.pos Γ.R _ Γ.positive j.val.ceiling_ge
  refine ⟨Γ.cost*B,mul_pos Γ.cost_pos hb,?_⟩
  intro N H l e R k
  have hi := R.start j
  have he := Γ.energy (t:=range H) (w:=fun _ => 1)
    (f:=fun i => ordinary E k (j.val.index (step e l i)))
    (B:=H * (B * scaleBound β Γ.σ k ^ 2)) (by simp) (by positivity)
    (fun _ _ => (ord_entire _ _ _).differentiableOn) (by
      intro s hs hr
      have hh := hB k _ _ _ R.pos (Line.index_pos (Line.step_pos hi 0))
        (fun i hI => by rw [← Line.step_formula hi];exact j.val.index_cap (R.top i hI) R.base)
        R.long Γ.σ (by linarith [r.edge_lo,Γ.margin]) s hr hs
      refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
      intro i _
      dsimp only
      rw [one_mul,Line.step_formula hi i])
  simp only [one_mul] at he
  exact he.trans_eq (by ring)

end Arena

end Degree
