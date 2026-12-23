import Degree.Mesh
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- A finite convex mean. -/
structure Law (D : ℕ) where
  w : Fin D → ℝ
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

namespace Law
variable {D : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

def fair (h : 0 < D) : Law D where
  w _ := (D:ℝ)⁻¹
  nn _ := by positivity
  mass := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

def sure (k : Fin D) : Law D where
  w i := if i = k then 1 else 0
  nn i := by split <;> simp
  mass := by simp

def blend (μ ν : Law D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b=1) : Law D where
  w i := a * μ.w i + b * ν.w i
  nn i := add_nonneg (mul_nonneg ha (μ.nn i)) (mul_nonneg hb (ν.nn i))
  mass := by rw [sum_add_distrib,← mul_sum,← mul_sum,μ.mass,ν.mass,mul_one,mul_one,ht]

def avg (μ : Law D) (f : Fin D → V) := ∑ i, μ.w i • f i

@[simp] lemma sure_eval (f : Fin D → V) (k : Fin D) : (sure k).avg f = f k := by
  simp [avg,sure,ite_smul]

lemma fair_zero {f : Fin D → V} (hd : 0 < D) (hf : ∑ i, f i = 0) :
    (fair hd).avg f = 0 := by
  simp only [avg,fair,← smul_sum,hf,smul_zero]

@[simp] lemma blend_avg (μ ν : Law D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : a+b=1) (f : Fin D → V) :
    (μ.blend ν ha hb ht).avg f = a • μ.avg f + b • ν.avg f := by
  simp only [avg,blend,add_smul,mul_smul,sum_add_distrib,smul_sum]

end Law

variable {D : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

def choices (S : Set ℕ) (X : ℕ → Fin D → V) : Set V :=
  {x | ∃ (P : Finset ℕ) (μ : ℕ → Law D), ↑P ⊆ S ∧ ∑ p ∈ P, (μ p).avg (X p) = x}

lemma pad {X : ℕ → Fin D → V} (hd : 0 < D) (hz : ∀ p, ∑ i, X p i = 0)
    (μ : ℕ → Law D) {P Q : Finset ℕ} (h : P ⊆ Q) :
    ∃ ν : ℕ → Law D, ∑ p ∈ Q, (ν p).avg (X p) = ∑ p ∈ P, (μ p).avg (X p) := by
  let ν := fun p => if p ∈ P then μ p else Law.fair hd
  refine ⟨ν,?_⟩
  rw [← sum_subset h (show ∀ p ∈ Q, p ∉ P → (ν p).avg (X p) = 0 from
    fun p _ hp => by rw [show ν p = _ from if_neg hp,Law.fair_zero hd (hz p)])]
  exact sum_congr rfl fun p hp => by simp [ν,hp]

lemma choices_convex {S : Set ℕ} {X : ℕ → Fin D → V} (hd : 0 < D)
    (hz : ∀ p, ∑ i, X p i = 0) : Convex ℝ (choices S X) := by
  rintro x ⟨P,μ,hp,hx⟩ y ⟨Q,ν,hq,hy⟩ a b ha hb ht
  obtain ⟨μ',hu⟩ := pad hd hz μ (subset_union_left (s₁:=P) (s₂:=Q))
  obtain ⟨ν',hv⟩ := pad hd hz ν (subset_union_right (s₁:=P) (s₂:=Q))
  refine ⟨P ∪ Q,fun p => (μ' p).blend (ν' p) ha hb ht,?_,?_⟩
  · rw [coe_union]
    exact Set.union_subset hp hq
  · simp only [Law.blend_avg,sum_add_distrib,← smul_sum,hu,hv,hx,hy]

end Degree
