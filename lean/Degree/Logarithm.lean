import Degree.Drift
import Degree.PrimaryGerm

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Canonical unitary logarithm for the half-degree d. -/
def raw (E : Curve) (d : ℕ) (s : ℂ) :=
  primary E d s + ∑' u, fullCell E d u s

def center (E : Curve) (d : ℕ) (s : ℂ) :=
  raw E d s - dim d * drift E s

/-- Supersingular odd-harmonic correction, before its parity sign. -/
def fixedPart (E : Curve) (s : ℂ) :=
  (∑' k, spikeSum E k s) + ∑' u, oddCell E u s

variable {E : Curve} {d : ℕ}

lemma raw_hol (h : SmoothPrime E) (hd : 0 < d) :
    DifferentiableOn ℂ (raw E d) (half (1/2)) := by
  refine (h.hol hd).add ((full_normal E d).hol (fun u => ?_))
  unfold fullCell
  by_cases hp : E.Good u.1
  · simp only [if_pos hp]
    exact (differentiableOn_const _).mul (cell_entire u).differentiableOn
  · simp only [if_neg hp]
    exact differentiableOn_const _

lemma center_hol (h : SmoothPrime E) (hd : 0 < d) :
    DifferentiableOn ℂ (center E d) (half (1/2)) :=
  (raw_hol h hd).sub ((differentiableOn_const _).mul (drift_hol E))

lemma fixed_hol (h : ThinSS E) :
    DifferentiableOn ℂ (fixedPart E) (half (3/4)) := by
  have hh := (odd_normal E).hol (fun u => by
    unfold oddCell
    by_cases hp : E.SS u.1 ∧ ¬Even (u.2+2)
    · simp only [if_pos hp]
      exact (cell_entire _).differentiableOn
    · simp only [if_neg hp]
      exact differentiableOn_const _)
  exact h.hol.add (hh.mono (fun z (hz : 3/4 < z.re) => show 1/2 < z.re by linarith))

lemma drift_symm (E : Curve) (z : ℂ) : drift E (conj z) = conj (drift E z) := by
  simp [drift,Complex.conj_tsum,driftCell,logCell,atom_conj,apply_ite,map_ofNat]

lemma fixed_symm (E : Curve) (z : ℂ) : fixedPart E (conj z) = conj (fixedPart E z) := by
  simp [fixedPart,Complex.conj_tsum,spikeSum,oddCell,logCell,atom_conj,apply_ite,map_ofNat]

lemma raw_symm (E : Curve) (d : ℕ) (z : ℂ) : raw E d (conj z) = conj (raw E d z) := by
  simp [raw,primary,first,Complex.conj_tsum,fullCell,logCell,atom_conj,apply_ite,map_ofNat]

lemma center_symm (E : Curve) (d : ℕ) (z : ℂ) : center E d (conj z) = conj (center E d z) := by
  simp [center,raw_symm,drift_symm]

/-- Exact splitting on the working strip. The first sum need not be
absolutely convergent over individual primes. -/
theorem center_repr (h : SmoothPrime E) (hd : 0 < d) {s : ℂ} (hs : 5/6 < s.re) :
    center E d s = (-1:ℂ)^d * fixedPart E s +
      (∑' k, ordinary E k d s) + ∑' u, ordCell E d u s := by
  rw [center,raw,h.split hd (by linarith : 3/4 < s.re),cell_series _ _ hs,fixedPart]
  ring

end Degree
