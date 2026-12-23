import Degree.ProductLaw

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory
open scoped Pointwise

namespace Random
variable {S : Set Dials} {u : ℕ → Dials}

lemma overlap (h : MeasurableSet S) (hp : 0 < law S) (hu : Tendsto u atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ S, u n * x ∈ S := by
  filter_upwards [hu.eventually (eventually_mem_set.mpr
    (Measure.div_mem_nhds_one_of_haar_pos law S h hp))] with n hn
  obtain ⟨y,hy,x,hx,e⟩ := Set.mem_div.mp hn
  exact ⟨x,hx,by rw [← e,div_mul_cancel];exact hy⟩

lemma recurrent (h : MeasurableSet S) (hu : Tendsto u atTop (𝓝 1)) :
    ∀ᵐ x ∂law, x ∈ S → ∃ᶠ n : ℕ in atTop, u n * x ∈ S := by
  let T := fun a : ℕ => S \ ⋃ n ≥ a, (fun z => u n * z) ⁻¹' S
  have hm (a) : MeasurableSet (T a) :=
    h.diff (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      h.preimage (continuous_const.mul continuous_id).measurable)
  have hn (a) : law (T a) = 0 := by
    by_contra! hh
    obtain ⟨n,hN,x,hx,hux⟩ := ((eventually_ge_atTop a).and
      (overlap (hm a) (pos_of_ne_zero hh) hu)).exists
    exact hx.2 (Set.mem_iUnion₂.mpr ⟨n,hN,hux.1⟩)
  rw [ae_iff]
  apply measure_mono_null _ (measure_iUnion_null hn)
  intro x hx
  change ¬(x ∈ S → ∃ᶠ n : ℕ in atTop, u n * x ∈ S) at hx
  obtain ⟨hs,hf⟩ := Classical.not_imp.mp hx
  rw [frequently_atTop] at hf
  push Not at hf
  obtain ⟨a,ha⟩ := hf
  refine Set.mem_iUnion.mpr ⟨a,hs,?_⟩
  intro he
  obtain ⟨n,hn,hx'⟩ := Set.mem_iUnion₂.mp he
  exact ha n hn hx'

def adjust (p : ℕ) (t : ℝ) : Dials := fun q => if q = p then Circle.exp t else 1

lemma adjust_zero (p : ℕ) : adjust p 0 = 1 := by
  funext i
  simp [adjust]

lemma adjust_cont (p : ℕ) : Continuous (adjust p) := by
  apply continuous_pi
  intro q
  unfold adjust
  split <;> first | exact Circle.exp.continuous | exact continuous_const

def lapse (n : ℕ) := 1/((n:ℝ)+1)

lemma lapse_pos (n : ℕ) : 0 < lapse n := by unfold lapse;positivity

lemma lapse_zero : Tendsto lapse atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def returns (S : Set Dials) (x : Dials) :=
  ∀ p, (∃ᶠ n : ℕ in atTop, adjust p (lapse n) * x ∈ S) ∧
        (∃ᶠ n : ℕ in atTop, adjust p (-lapse n) * x ∈ S)

lemma returns_ae (h : MeasurableSet S) :
    ∀ᵐ x ∂law, x ∈ S → returns S x := by
  have ht (p) : Tendsto (adjust p) (𝓝 0) (𝓝 1) :=
    adjust_zero p ▸ (adjust_cont p).tendsto 0
  have hv : Tendsto (fun n => -lapse n) atTop (𝓝 0) := by simpa using lapse_zero.neg
  have h1 := ae_all_iff.mpr fun p => recurrent h ((ht p).comp lapse_zero)
  have h2 := ae_all_iff.mpr fun p => recurrent h ((ht p).comp hv)
  exact (h1.and h2).mono fun _ he hx p => ⟨he.1 p hx,he.2 p hx⟩

end Random

end Degree
