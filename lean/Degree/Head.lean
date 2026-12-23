import Degree.Fill
import Degree.Far

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {E : Curve} {F : Completion} {A : Arena} {β δ : ℝ} {J : Finset Line}
  {v : A.Vectors J} {e : ℕ} {Γ : A.Rims (leftEdge β)}

/-- Data already fixed at the first cutoff. Its density is chosen independently
of the length of the subsequent intermediate band. -/
structure Head (Γ : A.Rims (leftEdge β)) (E : Curve) (v : A.Vectors J) (e : ℕ) (δ : ℝ) where
  U : Finset Pair
  b : ℕ
  saved : Holds U b
  high_error : ∀ d, ‖A.high E d - ∑ u ∈ U, A.read (ordCell E d u)‖ ≤ δ
  small : Γ.small E J (δ^2/2) b
  f : Dials → ℝ
  cylinders : Depends (band E 0 b) f
  nn : ∀ x, 0 ≤ f x
  cap : ∀ x, f x ≤ 1
  close : ∀ x, 0 < f x → ‖A.frame E J e U b x - v‖ < 2*δ
  η : ℝ
  pos : 0 < η
  lower : ∀ᶠ H : ℕ in atTop, ∀ z, H * η ≤ visits E H z f

theorem fix_head (Γ : A.Rims (leftEdge β)) (g : ClassicalData E F) (h : P3 F)
    (s : SmoothPrime E) (C : CM.Points E) (r : WindowRate β)
    (ha : leftEdge β < A.K.lo) (hv : A.admissible v) (e : ℕ) (hd : 0 < δ) :
    Nonempty (Head Γ E v e δ) := by
  have hs := r.edge_lo.trans_lt Γ.margin
  obtain ⟨U,hu⟩ := high_truncate Γ (r.edge_lo.trans_lt ha) hs hd E
  obtain ⟨a₀,ht⟩ := Γ.eventually_small (s.mass C) (by linarith) J
    (show 0 < δ^2/2 by positivity)
  let a := max a₀ (U.sup Prod.fst + 1)
  have hU : Holds U a := (holds_above U).mono (le_max_right ..)
  have ht' : Γ.small E J (δ^2/2) a := ht.mono (le_max_left ..)
  have hT : Γ.small E J (δ^2) a :=
    fun P hp => (ht' P hp).trans (half_lt_self (sq_pos_of_pos hd))
  obtain ⟨b,hb,x,hx⟩ := fill_close g h s.spike (by linarith [r.edge_lo]) hU hT hv hd e
  let f := fun z => min 1 (max 0 (2*δ - ‖A.frame E J e U b z - v‖))
  have hF : Depends (band E 0 b) f := (A.frame_dep E J e (hU.mono hb.le)).map
    (φ:=fun y => min 1 (max 0 (2*δ - ‖y - v‖))) (by fun_prop)
  have hn (z) : 0 ≤ f z := le_min zero_le_one (le_max_left ..)
  have hp : 0 < f x := lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr hx))
  obtain ⟨η,he,hw⟩ := hF.positive (E:=E) (fun _ hi => (band_mem.mp hi).2) hn hp
  refine ⟨⟨U,b,hU.mono hb.le,hu,ht'.mono hb.le,f,hF,hn,fun _ => min_le_left ..,
    ?_,η,he,hw⟩⟩
  intro z hz
  exact sub_pos.mp ((lt_max_iff.mp (lt_min_iff.mp hz).2).resolve_left (lt_irrefl _))

end Arena

end Degree
