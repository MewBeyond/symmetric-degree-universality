import Degree.PositiveMode
import Degree.Separation

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {J : Finset Line} {A : Arena} {E : Curve}

def beam (A : Arena) (E : Curve) (J : Finset Line) (e p : ℕ) (z : Circle) :
    A.Vectors J := fun i => phase i.val e (E.θ p) z • A.basisWave p

def grid (A : Arena) (E : Curve) (J : Finset Line) (e p : ℕ) (k : Fin (gridSize J)) :=
  A.beam E J e p (mesh (gridSize J) k.val)

lemma grid_mean (A : Arena) (E : Curve) (J : Finset Line) (e p : ℕ) :
    ∑ k, A.grid E J e p k = 0 := by
  ext1 i
  rw [sum_apply]
  unfold grid beam
  rw [← sum_smul]
  have hh := phase_zero i e (E.θ p) 1
  simp only [mul_one] at hh
  rw [Fin.sum_univ_eq_sum_range (fun k => phase i.val e (E.θ p) (mesh (gridSize J) k)),
    hh,zero_smul]
  rfl

def pick (L : A.Test J) (p : ℕ) (j : J) : ℝ := part L j (A.basisWave p)

lemma pick_value (L : A.Test J) (E : Curve) (e p : ℕ) (z : Circle) :
    L (A.beam E J e p z) = response e (E.θ p) (pick L p) z := by
  rw [parts]
  unfold response
  exact sum_congr rfl fun j _ => map_smul (part L j) _ _

def liftTest (L : A.Test J) (j : J) := polar (part L j)

lemma pick_re (L : A.Test J) (i : J) {p : ℕ} (hp : E.Ord p) :
    signal E (liftTest L) i p = ((phasor i (E.θ p) (pick L p)).re:ℂ) := by
  have hx : A.reflect (A.basisWave p) = A.basisWave p :=
    reflect_read (A.all_seen (atom_entire p)) (atom_conj p)
  rw [signal,if_pos hp,phasor,Complex.re_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [liftTest,polar_agree _ hx]
  simp [pick,Complex.mul_re,lagCos]

lemma pick_summable (L : A.Test J) {u : ℕ → ℝ} (hu : Summable u)
    (hn : ∀ p, 0 ≤ u p) {a e : ℕ}
    (hh : ∀ p ∈ {p | a ≤ p ∧ E.Ord p}, ∀ k, L (A.grid E J e p k) ≤ u p)
    (i : J) : Summable (signal E (liftTest L) i) := by
  let r := signal E (liftTest L) i
  have ht : Summable (fun p => if a ≤ p then r p else 0) := by
    apply Summable.of_norm_bounded (hu.mul_left 2)
    intro p
    by_cases hp : a ≤ p ∧ E.Ord p
    · unfold r
      rw [if_pos hp.1,pick_re L i hp.2,Complex.norm_real,Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans
        (response_bound e hp.2.1.sine.ne' _ (fun k hk => ?_) i)
      rw [← pick_value]
      exact hh _ hp ⟨k,mem_range.mp hk⟩
    · have h : (if a ≤ p then r p else 0) = 0 := by
        split
        next hx => exact if_neg (fun h => hp ⟨hx,h⟩)
        next => rfl
      rw [h,norm_zero]
      exact mul_nonneg (by norm_num) (hn _)
  exact ht.congr_atTop ((eventually_ge_atTop a).mono fun _ h => if_pos h)

end Arena

end Degree
