import Degree.Prefix

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena

variable {A : Arena} {J : Finset Line} {E : Curve}
  {d k e l b : ℕ} {β δ : ℝ} {v : A.Vectors J} {Γ : A.Rims (leftEdge β)}

lemma read_center (h : SmoothPrime E) (ha : 5/6 < A.K.lo) (hd : 0 < d) :
    A.read (center E d) = (-1:ℂ)^d • A.read (fixedPart E) +
      A.mainVector E d + A.high E d := by
  have h1 := (seen (A:=A) (by linarith : 3/4 < A.K.lo) (fixed_hol h.spike)).mul ((-1:ℂ)^d)
  have h2 := seen (A:=A) (by linarith : 3/4 < A.K.lo) ((ord_normal_main h hd).hol
    (fun i => (ord_entire _ i _).differentiableOn))
  have h3 := seen ha ((ord_normal E d).hol (fun u => (cell_diff _ _ u).differentiableOn))
  rw [← read_mul (seen (by linarith : 3/4 < A.K.lo) (fixed_hol h.spike)),
    mainVector,high,← read_add h1 h2,← read_add (h1.add h2) h3]
  refine read_germ (seen (by linarith : 1/2 < A.K.lo) (center_hol h hd)) ?_
  intro z hz
  filter_upwards [(open_half _).mem_nhds (inside ha hz)] with s hs
  exact center_repr h hd hs

def remainder (A : Arena) (E : Curve) (J : Finset Line) (U : Finset Pair) (n : ℕ) :
    A.Vectors J :=
  fun j => A.high E (j.val.index n) - ∑ u ∈ U, A.read (ordCell E (j.val.index n) u)

def centered (A : Arena) (E : Curve) (J : Finset Line) (n : ℕ) : A.Vectors J :=
  fun j => A.read (center E (j.val.index n))

theorem decompose (h : SmoothPrime E) (ha : 5/6 < A.K.lo)
    (hJ : ∀ j : J, 0 < j.val.eval (2*l+e)) (hk : b ≤ 2^k) (U : Finset Pair) :
    A.centered E J (2*l+e) = A.frame E J e U b (spin E ^ l) +
      A.middle E J e k b (limitAt k) (spin E ^ l) + A.farPart E J k (2*l+e) +
      A.remainder E J U (2*l+e) := by
  funext j
  simp only [centered,Pi.add_apply,frame,farPart,remainder,read_center h ha (Line.index_pos (hJ j)),
    Line.step_sign _ (hJ j).le,harmonic_eq (hJ j).le,prefix_sample j (hJ j).le,middle_split hk]
  abel

lemma Head.higher (D : Head Γ E v e δ) (hd : 0 < δ) (n : ℕ) :
    ‖A.remainder E J D.U n‖ ≤ δ :=
  (pi_norm_le_iff_of_nonneg hd.le).mpr fun j => D.high_error (j.val.index n)

end Arena

end Degree
