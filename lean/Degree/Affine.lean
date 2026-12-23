import Degree.PathWeight

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- A half-degree is a positive-slope integral affine form.
Finite sets remove any possibility of coincident pairs. -/
@[ext] structure Line where
  a : ℕ
  b : ℤ
  pos : 0 < a
  deriving DecidableEq

def Line.eval (j : Line) (n : ℕ) := (j.a*n + j.b : ℤ)
def Line.index (j : Line) (n : ℕ) := (j.eval n).toNat

def Line.prev (j : Line) : Line := ⟨j.a,j.b-1,j.pos⟩

variable {J : Finset Line}

def path (i : J) := Finset.univ.filter (fun j : J => j.val.a = i.val.a)

@[simp] lemma mem_path (i j : J) : j ∈ path i ↔ j.val.a = i.val.a := by simp [path]

def lag (i j : J) : ℤ := j.val.b-i.val.b

lemma same_lag {i j : J} (h : j ∈ path i) : lag i j = 0 ↔ j = i := by
  constructor
  · exact fun he => Subtype.ext (Line.ext ((mem_path i j).mp h) (sub_eq_zero.mp he))
  · rintro rfl; simp [lag]

lemma lag_unique {i j k : J} (hj : j ∈ path i) (hk : k ∈ path i) (h : lag i j = lag i k) :
    j = k :=
  Subtype.ext (Line.ext (((mem_path _ _).mp hj).trans ((mem_path _ _).mp hk).symm)
    (by unfold lag at h;omega))

def row (x : J → ℂ) (i : J) : ℂ :=
  ∑ j ∈ path i, (pathWeight (lag i j):ℂ) * x j

def neighbor (x : J → ℂ) (i : J) (k : ℤ) :=
  ∑ j ∈ path i with lag i j = k, x j

lemma row_formula (x : J → ℂ) (i : J) :
    row x i = x i - (neighbor x i (-1) + neighbor x i 1)/2 := by
  have hd : ∑ j ∈ path i, (if j = i then x j else 0) = x i := by simp
  unfold row
  unfold neighbor
  rw [sum_filter,sum_filter,← sum_add_distrib,sum_div]
  conv_rhs => lhs; rw [← hd]
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun j hj => ?_)
  have he := same_lag hj
  unfold pathWeight
  simp only [Int.natAbs_eq_zero,he]
  simp only [Int.natAbs_eq_iff,Nat.cast_one]
  by_cases h : j = i
  · subst j; simp [lag]
  by_cases h1 : lag i j = 1
  · simp [h,h1]; ring
  by_cases h2 : lag i j = -1
  · simp [h,h2]; ring
  simp [h,h1,h2]

end Degree
