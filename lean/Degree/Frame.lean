import Degree.HarmonicPhase
import Degree.BandScore
import Degree.Logarithm

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {E : Curve} {A : Arena} {J : Finset Line} {e l a b : ℕ}

lemma aim.scale {x : A.Space} (hx : A.aim x) {c : ℂ} (hc : conj c = c) :
    A.aim (c • x) := by
  refine ⟨?_,by rw [reflect_scale,hx.2,hc]⟩
  obtain ⟨f,hf,he⟩ := hx.1
  exact ⟨fun z => c*f z,fun z hz => analyticAt_const.mul (hf z hz),
    (Panel.view_mul hf.continuousOn c).trans (congrArg (c • ·) he)⟩

lemma aim.real {x : A.Space} (hx : A.aim x) (r : ℝ) : A.aim (r • x) := by
  rw [← Complex.coe_smul]
  exact hx.scale (Complex.conj_ofReal _)

lemma aim.sum {ι : Type} {f : ι → A.Space} {t : Finset ι}
    (hf : ∀ i ∈ t, A.aim (f i)) : A.aim (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty];exact A.aim_zero
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

lemma harmonic_aim (A : Arena) (E : Curve) (j : Line) (e : ℕ) (u : Pair) (z : Dials) :
    A.aim (A.harmonic E j e u z) := by
  rw [harmonic]
  split
  · refine (aim_read (A.all_seen (cell_entire _)) ?_).real _
    intro w
    simp only [logCell,atom_conj,map_div₀,map_pow,map_natCast]
  · exact A.aim_zero

lemma chosen_aim (A : Arena) (E : Curve) (J : Finset Line) (e a b : ℕ) (z : Dials) :
    A.admissible (A.chosen E J e a b z) := by
  intro j
  rw [chosen,sum_apply]
  exact aim.sum fun p _ =>
    (aim_read (A.all_seen (atom_entire p)) (atom_conj p)).real _

def frame (A : Arena) (E : Curve) (J : Finset Line) (e : ℕ)
    (U : Finset Pair) (b : ℕ) (z : Dials) : A.Vectors J :=
  fun j => j.val.mark e • A.read (fixedPart E) +
    (∑ u ∈ U, A.harmonic E j.val e u z) + A.chosen E J e 0 b z j

lemma frame_aim (h : ThinSS E) (ha : 3/4 < A.K.lo)
    (J : Finset Line) (e : ℕ) (U : Finset Pair) (b : ℕ) (z : Dials) :
    A.admissible (A.frame E J e U b z) := by
  intro j
  have he : conj (j.val.mark e) = j.val.mark e := by simp [Line.mark]
  exact (((aim_read (seen ha (fixed_hol h)) (fixed_symm E)).scale he).add
    (aim.sum fun u _ => A.harmonic_aim E j.val e u z)).add
      (A.chosen_aim E J e 0 b z j)

end Arena

end Degree
