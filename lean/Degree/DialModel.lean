import Degree.Prefix
import Degree.PrefixModel

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {A : Arena} {E : Curve} {J : Finset Line} {e : ℕ} {α : ℝ}

/-- Approximation on finitely many coordinates with every occurrence
of a prime using the same dial. -/
def preview (A : Arena) (E : Curve) (J : Finset Line) (e k : ℕ) (z : Dials) :=
  A.frame E J e (tiles k) k z + A.middle E J e k k (limitAt k) z

lemma preview_dep (A : Arena) (E : Curve) (J : Finset Line) (e k : ℕ) :
    Depends (band E 0 (limitAt k)) (A.preview E J e k) := by
  have hk : k ≤ limitAt k := Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  rw [band_join (Nat.zero_le k) hk]
  exact ((A.frame_dep E J e (tiles_hold k)).pair (A.middle_dep E J e k k (limitAt k))).map
    (φ:=fun x => x.1+x.2) (by fun_prop)

def pitch (A : Arena) (E : Curve) (J : Finset Line) (e : ℕ) :=
  (fun j : J => j.val.mark e • A.read (fixedPart E) : A.Vectors J)

def chord (A : Arena) (E : Curve) (J : Finset Line) (e : ℕ) (z : Dials) (u : Pair) :
    A.Vectors J := fun j => A.harmonic E j.val e u z

def model (A : Arena) (E : Curve) (J : Finset Line) (e : ℕ) (z : Dials) : A.Vectors J :=
  A.pitch E J e + (∑' u, A.chord E J e z u) + ∑' k, A.randomBlock E J e k z

lemma preview_eq (A : Arena) (E : Curve) (J : Finset Line) (e k : ℕ) (z : Dials) :
    A.preview E J e k z = A.pitch E J e + (∑ u ∈ tiles k, A.chord E J e z u) +
    ∑ i ∈ range k, A.randomBlock E J e i z := by
  rw [block_prefix,middle_split Nat.lt_two_pow_self.le,preview]
  funext j
  simp only [frame,Pi.add_apply,sum_apply,chord,pitch,add_assoc]

lemma harmonic_cost (Γ : A.Rims α) (hs : 5/6 < Γ.σ)
    (E : Curve) (j : Line) (e : ℕ) (z : Dials) (u : Pair) :
    ‖A.harmonic E j e u z‖ ≤ Real.sqrt Γ.cost * strongCost Γ.σ u := by
  rw [harmonic]
  split
  next ho =>
    rw [← Complex.coe_smul,← read_mul (A.all_seen (cell_entire u))]
    apply Γ.single (strong_nn _ _) ((cell_entire _).const_mul _).differentiableOn
    intro s h _
    dsimp only
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (phase_bound _ _ (ho.harmonic (by omega)).1 _)
      (logCell_cost u s) (norm_nonneg _) (by positivity)).trans (atom_strong ho hs h _)
  next =>
    rw [norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (strong_nn _ _)

lemma chord_sum (Γ : A.Rims α) (hs : 5/6 < Γ.σ) (E : Curve)
    (J : Finset Line) (e : ℕ) (z : Dials) : Summable (A.chord E J e z) :=
  Summable.of_norm_bounded ((strong_sum hs).mul_left (Real.sqrt Γ.cost))
    fun u => (pi_norm_le_iff_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (strong_nn _ u))).mpr
      fun j => harmonic_cost Γ hs E j.val e z u

theorem preview_limit (Γ : A.Rims α) (hs : 5/6 < Γ.σ) {z : Dials}
    (hz : z ∈ A.regular E J e) :
    Tendsto (fun k => A.preview E J e k z) atTop (𝓝 (A.model E J e z)) := by
  have hh : Tendsto (fun U : Finset Pair => ∑ u ∈ U, A.chord E J e z u) atTop
      (𝓝 (∑' u, A.chord E J e z u)) := (chord_sum Γ hs E J e z).hasSum
  have hv : Summable (fun k => A.randomBlock E J e k z) := Summable.of_norm hz
  simp_rw [preview_eq]
  exact (tendsto_const_nhds.add (hh.comp tiles_tend)).add hv.hasSum.tendsto_sum_nat

end Arena

end Degree
