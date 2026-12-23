import Degree.Triangle

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-! Nonnegative kernels at every pairwise difference before taking absolute values. -/

namespace Fejer

variable {ι : Type} (s : Finset ι) (x : ι → ℝ)

def packet (c : ι → ℂ) (u : ℝ) : ℂ := ∑ i ∈ s, c i * cis (u*x i)

def energy (M : ℕ) (f : ℝ → ℂ) : ℝ :=
  ∑ j ∈ range M, ∑ i ∈ range M, ‖f ((i:ℝ)-j)‖^2

lemma expansion (c : ι → ℂ) (u : ℝ) :
    (‖packet s x c u‖^2 : ℝ) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j) * cis (u*(x i-x j))).re := by
  conv_lhs => rw [← Complex.ofReal_re (‖packet s x c u‖^2), Complex.ofReal_pow,
    ← Complex.mul_conj']
  simp only [packet, map_sum,map_mul,sum_mul_sum,Complex.re_sum, mul_sub,cis_sub]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg Complex.re (by ring)

lemma gram (M : ℕ) (c : ι → ℂ) :
    energy M (packet s x c) =
    ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j)).re * tri M (x i-x j) := by
  have h (a : ℂ) (z : ℝ) :
      a.re * tri M z = ∑ i ∈ range M, ∑ j ∈ range M, (a*cis (((i:ℝ)-j)*z)).re := by
    calc
      _ = (a*(tri M z:ℂ)).re := by simp
      _ = _ := by rw [tri_complex];simp only [mul_sum,Complex.re_sum]
  simp only [energy, expansion,h]
  rw [sum_comm]
  simp_rw [sum_comm (s:=range M) (t:=s)]

theorem enlarge (M : ℕ) (c : ι → ℂ) (a : ι → ℝ) (ha : ∀ i ∈ s, ‖c i‖ ≤ a i) :
    energy M (packet s x c) ≤ energy M (packet s x fun i => (a i:ℂ)) := by
  rw [gram,gram]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans ?_) (tri_pos _ _)
  rw [norm_mul,Complex.norm_conj];simp
  exact mul_le_mul (ha i hi) (ha j hj) (norm_nonneg _) ((norm_nonneg _).trans (ha i hi))

lemma dominate {J L : ℕ} (hL : L ≤ J) (f : ℝ → ℂ) :
    (J:ℝ)*(∑ i ∈ range L, ‖f i‖^2) ≤ energy (2*J) f := by
  let g := fun j i : ℕ => ‖f ((i:ℝ)-j)‖^2
  calc
    _ = ∑ _j ∈ range J, ∑ i ∈ range L, ‖f i‖^2 := by
      rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ j ∈ range J, ∑ i ∈ range (2*J), g j i := by
      apply sum_le_sum
      intro j hj
      rw [mem_range] at hj
      calc
        _ ≤ ∑ i ∈ range (j+L), g j i := by
          rw [sum_range_add]
          apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sq_nonneg _)
          apply le_of_eq
          simp [g]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

end Fejer

end Degree
