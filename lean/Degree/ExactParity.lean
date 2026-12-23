import Degree.ExactRuns
import Degree.Parity

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- One limit for every translated window of an admissible length. -/
def WindowLimit (β : ℝ) (e : ℕ) (P : ℕ → Prop) (b : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ H, Length β N H →
    |(hits e P N H:ℝ)/H - b| < δ

variable {J : Finset Line} {β b : ℝ} {e N H : ℕ} {P Q : ℕ → Prop}

lemma count_step (P : ℕ → Prop) (e H N : ℕ) :
    hits e P N H ≤
    ((range (H/2)).filter (fun i => P (step e (origin e N) i))).card + 1 := by
  apply le_trans _ (card_insert_le (H/2) _)
  apply card_le_card_of_injOn (fun n => n/2 - origin e N)
  · intro n hn
    obtain ⟨hr,he,hp⟩ := mem_filter.mp hn
    rw [mem_Ico] at hr
    rw [mem_coe,mem_insert]
    dsimp only
    by_cases hh : n/2-origin e N = H/2
    · exact Or.inl hh
    right
    have heq : step e (origin e N) (n/2-origin e N) = n := by
      unfold step origin
      omega
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold origin at *;omega),heq.symm ▸ hp⟩
  · intro i hi j hj hij
    obtain ⟨hi,hi',_⟩ := mem_filter.mp hi
    obtain ⟨hj,hj',_⟩ := mem_filter.mp hj
    rw [mem_Ico] at hi hj
    dsimp only at hij
    unfold origin at hij
    omega

lemma error_step (he : e < 2) (hb : b ∈ Set.Icc (0:ℝ) 1) {δ : ℝ} (hd : 0 < δ)
    (hH : 4 < (H:ℝ)*δ)
    (ht : |(∑ i ∈ range (H/2), if P (step e (origin e N) i) then (1:ℝ) else 0) -
      ((H/2:ℕ):ℝ)*b| ≤ ((H/2:ℕ):ℝ) * δ) :
    |(hits e P N H:ℝ)/H - b/2| < δ := by
  rw [sum_boole,abs_le] at ht
  have h0 := Nat.cast_le (α:=ℝ) |>.mpr (step_count he P H N)
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr (count_step P e H N)
  rw [Nat.cast_add,Nat.cast_one] at h1
  have hv : ((H/2:ℕ):ℝ)*2 ≤ H := by exact_mod_cast Nat.div_mul_le_self H 2
  have hw : (H:ℝ) ≤ ((H/2:ℕ):ℝ)*2+1 := by exact_mod_cast (show H ≤ H/2*2+1 by omega)
  have ha : 0 < (H:ℝ) := pos_of_mul_pos_left (by linarith : (0:ℝ) < H*δ) hd.le
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ ha,div_lt_iff₀ ha]
  have hl := mul_le_mul_of_nonneg_right hv hd.le
  have hu := mul_le_mul_of_nonneg_right hv hb.1
  have hi := mul_le_mul_of_nonneg_right hw hb.1
  constructor <;> linarith [hb.2]

end Degree
