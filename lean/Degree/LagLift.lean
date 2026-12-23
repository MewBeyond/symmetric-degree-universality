import Degree.Parity

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

def extended (J : Finset Line) := J ∪ J.image Line.prev

variable {J : Finset Line}

def frontIndex (j : J) : extended J := ⟨j.val,mem_union_left _ j.property⟩

def backIndex (j : J) : extended J :=
  ⟨j.val.prev,mem_union_right _ (mem_image_of_mem Line.prev j.property)⟩

lemma prev_index (j : Line) (n : ℕ) : j.prev.index n + 1 = j.index n ↔ 0 < j.eval n := by
  unfold Line.index Line.eval Line.prev
  dsimp only
  omega

lemma prev_big (j : Line) {n : ℕ} (hn : 1 < j.eval n) :
    0 < j.prev.index n := by
  unfold Line.index Line.eval Line.prev
  unfold Line.eval at hn
  dsimp only
  omega

lemma all_large (J : Finset Line) :
    ∀ᶠ n : ℕ in atTop, ∀ j : J, 1 < j.val.eval n := by
  rw [Filter.eventually_all]
  intro j
  filter_upwards [eventually_gt_atTop (j.val.b.natAbs + 1)] with n hn
  have ht := Nat.le_mul_of_pos_left n j.val.pos
  unfold Line.eval
  rw [← Nat.cast_mul]
  omega

namespace Arena
variable {A : Arena} {v : A.Vectors J} {b : A.Space}

def along (v : A.Vectors J) (b : A.Space) (i : Line) (j : J) :=
  if j.val.a = i.a ∧ j.val.b ≤ i.b then v j - b else 0

def increments (A : Arena) {J : Finset Line} (v : A.Vectors J) (b : A.Space) :
    A.Vectors (extended J) := fun i => ∑ j : J, along v b i.val j

lemma along_step (i j : J) :
    along v b i.val j - along v b i.val.prev j = if j = i then v j-b else 0 := by
  by_cases h : j = i
  · subst j
    simp [along,Line.prev]
  have hm : j.val.a = i.val.a → j.val.b ≠ i.val.b :=
    fun ha hb => h (Subtype.ext (Line.ext ha hb))
  have ht : j.val.a = i.val.a ∧ j.val.b ≤ i.val.b ↔
      j.val.a = i.val.a ∧ j.val.b ≤ i.val.b-1 := by
    constructor
    · exact fun ⟨h1,h2⟩ => ⟨h1,by have := hm h1;omega⟩
    · exact fun ⟨h1,h2⟩ => ⟨h1,by omega⟩
  simp only [along,Line.prev,ht,if_neg h,sub_self]

theorem increment_diff (i : J) : A.increments v b (frontIndex i) -
    A.increments v b (backIndex i) = v i-b := by
  change (∑ j : J, along v b i.val j) - (∑ j : J, along v b i.val.prev j) = _
  simp only [← sum_sub_distrib,along_step,Fintype.sum_ite_eq']

lemma inc_admissible (hv : A.admissible v) (hb : A.aim b) :
    A.admissible (A.increments v b) := by
  intro i
  apply aim.sum
  intro j _
  rw [along]
  split
  · exact (hv j).sub hb
  · exact A.aim_zero

end Arena

end Degree
