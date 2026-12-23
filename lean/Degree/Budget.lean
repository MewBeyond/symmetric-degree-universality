import Degree.PacketCost

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {ι : Type}

lemma sum_tail {f : ℕ → ℝ} (h : Summable f) {δ : ℝ} (hd : 0 < δ) :
    ∃ a : ℕ, ∀ t : Finset ℕ, (∀ p ∈ t, a ≤ p) → ∑ p ∈ t, f p < δ := by
  obtain ⟨s,hs⟩ := summable_iff_vanishing.mp h _ (gt_mem_nhds hd)
  obtain ⟨a,ha⟩ := exists_nat_subset_range s
  exact ⟨a,fun t ht => hs t (disjoint_left.mpr fun p hp hq =>
    (mem_range.mp (ha hq)).not_ge (ht p hp))⟩

/-- Replace just a finite set of coordinates. -/
def patch (P : Finset ℕ) (y : P → ι) (z : ℕ → ι) (p : ℕ) :=
  if h : p ∈ P then y ⟨p,h⟩ else z p

@[simp] lemma patch_on {P : Finset ℕ} (y : P → ι) (z : ℕ → ι) (p : P) :
    patch P y z p.val = y p := dif_pos p.property

lemma patch_off {P : Finset ℕ} {p : ℕ} (y : P → ι) (z : ℕ → ι) (hp : p ∉ P) :
    patch P y z p = z p := dif_neg hp

namespace Arena.Rims
variable {A : Arena} {α : ℝ} {E : Curve} {J : Finset Line} {δ : ℝ} {a : ℕ}
  {Γ : A.Rims α}

def small (Γ : A.Rims α) (E : Curve) (J : Finset Line) (δ : ℝ) (a : ℕ) :=
  ∀ P : Finset ℕ, (∀ p ∈ P, a ≤ p) → Γ.fee J * ∑ p ∈ P, (2 * bodyCost E Γ.σ p)^2 < δ

lemma eventually_small (Γ : A.Rims α) (h : MassInv E) (hs : 3/4 < Γ.σ)
    (J : Finset Line) (hd : 0 < δ) :
    ∃ a, Γ.small E J δ a := by
  have ht : Summable fun p => (2 * bodyCost E Γ.σ p)^2 := by
    simp_rw [mul_pow]
    exact (body_square h hs).mul_left _
  obtain ⟨a,ha⟩ := sum_tail ht (div_pos hd (Γ.fee_pos (J:=J)))
  exact ⟨a, fun P hP => (lt_div_iff₀' Γ.fee_pos).mp (ha P hP)⟩

lemma small.mono (h : Γ.small E J δ a) {b : ℕ} (hab : a ≤ b) : Γ.small E J δ b :=
  fun P hp => h P (fun p h => hab.trans (hp p h))

end Arena.Rims

end Degree
