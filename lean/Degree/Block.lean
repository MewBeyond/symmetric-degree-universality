import Degree.Scale
import Degree.Curve

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

def block (k : ℕ) : Finset ℕ := Icc (2^k) (4*2^k)

def goodBlock (E : Curve) (k : ℕ) := (block k).filter E.Good

def ordBlock (E : Curve) (k : ℕ) := (block k).filter E.Ord

lemma block_size (k : ℕ) : (#(block k) : ℝ) ≤ 4 * dy k 1 := by
  rw [block,Nat.card_Icc,dy_one]
  exact_mod_cast (by have : 0 < 2^k := by positivity
                     omega : 4*2^k+1-2^k ≤ (4:ℕ)*2^k)

lemma block_le {k p : ℕ} (h : p ∈ block k) : dy k 1 ≤ p ∧ (p:ℝ) ≤ 4*dy k 1 := by
  rw [dy_one]
  exact_mod_cast mem_Icc.mp h

lemma block_log {k p : ℕ} (h : p ∈ block k) :
    k*log 2 ≤ log p ∧ log p ≤ 2*logCost k := by
  obtain ⟨hl,hr⟩ := block_le h
  have hb := dy_pos k 1
  have ht := log_le_log hb hl
  have hu := log_le_log (hb.trans_le hl) hr
  rw [log_mul (by norm_num) hb.ne', dy_log,
    show (4:ℝ) = 2^2 by norm_num,log_pow] at hu
  rw [dy_log,one_mul] at ht
  norm_num at hu
  refine ⟨ht,?_⟩
  unfold logCost
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Nat.cast_nonneg (α:=ℝ) k]

lemma ord_subset {E : Curve} (k : ℕ) : ordBlock E k ⊆ goodBlock E k :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

lemma dy_root (k n : ℕ) (hn : 0 < n) :
    (2:ℝ)^(k/n) ≤ dy k (1/n) ∧ dy k (1/n) ≤ 2*(2:ℝ)^(k/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold dy
  constructor
  · rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hn']
    exact_mod_cast Nat.div_mul_le_self k n
  · rw [mul_comm (2:ℝ), ← pow_succ, ← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hn']
    have hu := Nat.mod_lt k hn
    have hv := Nat.div_add_mod k n
    exact_mod_cast (by nlinarith : k ≤ (k/n+1)*n)

lemma dy_third (k : ℕ) :
    (2:ℝ)^(k/3) ≤ dy k (1/3) ∧ dy k (1/3) ≤ 2*(2:ℝ)^(k/3) := by
  simpa using dy_root k 3 (by decide)

lemma dy_fourth (k : ℕ) :
    (2:ℝ)^(k/4) ≤ dy k (1/4) ∧ dy k (1/4) ≤ 2*(2:ℝ)^(k/4) := by
  simpa using dy_root k 4 (by decide)

end Degree
