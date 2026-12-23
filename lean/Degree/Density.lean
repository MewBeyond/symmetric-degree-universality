import Degree.Beam

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

def band (E : Curve) (a b : ℕ) := (Ico a b).filter E.Ord

lemma band_mem {E : Curve} {p a b : ℕ} :
    p ∈ band E a b ↔ (a ≤ p ∧ p < b) ∧ E.Ord p := by simp only [band,mem_filter,mem_Ico]

lemma band_join {E : Curve} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    band E a c = band E a b ∪ band E b c := by
  ext p
  simp only [band_mem,mem_union]
  constructor
  · rintro ⟨⟨h1,h2⟩,hp⟩
    rcases lt_or_ge p b with h|h
    · exact Or.inl ⟨⟨h1,h⟩,hp⟩
    · exact Or.inr ⟨⟨h,h2⟩,hp⟩
  · rintro (⟨⟨h1,h2⟩,hp⟩|⟨⟨h1,h2⟩,hp⟩)
    · exact ⟨⟨h1,h2.trans_le hbc⟩,hp⟩
    · exact ⟨⟨hab.trans h1,h2⟩,hp⟩

lemma band_disjoint {E : Curve} {a b c : ℕ} : Disjoint (band E a b) (band E b c) :=
  disjoint_left.mpr fun _ hp hq => (band_mem.mp hp).1.2.not_ge (band_mem.mp hq).1.1

namespace Arena

variable {A : Arena} {E : Curve} {F : Completion} {J : Finset Line}

def admissible (A : Arena) {J : Finset Line} (v : A.Vectors J) := ∀ j, A.aim (v j)

/-- Closure after deletion of any initial segment of primes. -/
theorem convex_density (g : ClassicalData E F) (h : P3 F) (t : ThinSS E)
    {v : A.Vectors J} (hv : A.admissible v) (e a : ℕ) :
    v ∈ closure (choices {p | a ≤ p ∧ E.Ord p} (A.grid E J e)) := by
  by_contra ho
  obtain ⟨L,u,hp,hu,hn,hh⟩ :=
    separation (grid_pos J) (A.grid_mean E J e) ho
  have he (j : J) : part L j (v j) = 0 := by
    have hx := null_observers g h t (liftTest L) (pick_summable L hu hn hh) (hv j).1 j
    rw [liftTest,polar_agree _ (hv j).2] at hx
    exact Complex.ofReal_eq_zero.mp hx
  rw [parts] at hp
  simp only [he,sum_const_zero,lt_self_iff_false] at hp

theorem prescribed_band (g : ClassicalData E F) (h : P3 F) (t : ThinSS E)
    {v : A.Vectors J} (hv : A.admissible v) (e a : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ b : ℕ, a < b ∧ ∃ μ : ℕ → Law (gridSize J),
      ‖(∑ p ∈ band E a b, (μ p).avg (A.grid E J e p)) - v‖ < δ := by
  obtain ⟨x,⟨P,μ,hp,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (convex_density g h t hv e a) δ hd
  let b := a + P.sup id + 1
  have hb : a < b := by unfold b;omega
  have ht : P ⊆ band E a b := by
    intro p hP
    have hc : p ≤ P.sup id := le_sup (f:=id) hP
    exact band_mem.mpr ⟨⟨(hp hP).1,by unfold b;omega⟩,(hp hP).2⟩
  obtain ⟨ν,hν⟩ := pad (grid_pos J) (A.grid_mean E J e) μ ht
  exact ⟨b,hb,ν,by rw [hν,← dist_eq_norm,dist_comm];exact hx⟩

end Arena

end Degree
