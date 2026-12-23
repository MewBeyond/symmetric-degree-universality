import Degree.Returns

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory
namespace Random

/-- The prescribed rotation on an entire tail tends to the identity in
the product topology, with no bound on the angle required. -/
def beyond (u : Circle) (a : ℕ) : Dials := fun p => if a ≤ p then u else 1

lemma beyond_lim (u : Circle) : Tendsto (beyond u) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun p => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop p] with n hn
  simp only [beyond,if_neg hn.not_ge,Pi.one_apply]

lemma paired {S : Set Dials} (h : MeasurableSet S) (hp : 0 < law S) (u : Circle) :
    ∃ a : ℕ, ∃ x ∈ S, returns S x ∧ beyond u a * x ∈ S ∧ returns S (beyond u a * x) := by
  obtain ⟨Z,hz,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp (returns_ae h))
  have ht : 0 < law (S \ Z) := by rwa [measure_diff_null hn]
  obtain ⟨a,x,hx,hy⟩ := (overlap (h.diff hm) ht (beyond_lim u)).exists
  have hh (z : Dials) (h0 : z ∈ S \ Z) : returns S z :=
    (not_not.mp (mt (@hz z) h0.2)) h0.1
  exact ⟨a,x,hx.1,hh _ hx,hy.1,hh _ hy⟩

end Random

end Degree
