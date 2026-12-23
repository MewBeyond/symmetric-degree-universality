import Degree.Abel
import Degree.Rows
import Degree.Probe

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

namespace Boundary

/-- Residue seen by the logarithmically weighted Abel test. -/
structure Pulse (r : ℕ → ℂ) (b : ℂ) : Prop where
  exists_sum : ∀ u : ℝ, 0 < u → Summable (eTerm r (approach 0 u))
  limit : Tendsto (fun u : ℝ => (u:ℂ)*abel r (approach 0 u)) (𝓝[>] 0) (𝓝 b)

variable {r s : ℕ → ℂ} {b c : ℂ}

lemma Pulse.add (h : Pulse r b) (g : Pulse s c) :
    Pulse (fun n => r n+s n) (b+c) := by
  have he (z) : eTerm (fun n => r n+s n) z = fun n => eTerm r z n+eTerm s z n := by
    funext n;simp [eTerm,add_mul]
  constructor
  · intro u hu
    rw [he]
    exact (h.exists_sum u hu).add (g.exists_sum u hu)
  apply (h.limit.add g.limit).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [abel,abel,abel,he,(h.exists_sum u hu).tsum_add (g.exists_sum u hu),mul_add]

lemma Pulse.mul (h : Pulse r b) (a : ℂ) :
    Pulse (fun n => a*r n) (a*b) := by
  have he (z) : eTerm (fun n => a*r n) z = fun n => a*eTerm r z n := by
    funext n;simp [eTerm,mul_assoc]
  constructor
  · intro u hu
    rw [he]
    exact (h.exists_sum u hu).mul_left a
  apply (h.limit.const_mul a).congr'
  filter_upwards with u
  rw [abel,abel,he,tsum_mul_left,mul_left_comm]

lemma Pulse.force (h : Pulse r b) (hs : Summable r) : b = 0 :=
  tendsto_nhds_unique h.limit (quiet_abel hs 0)

def term (E : Curve) (t : ℝ) (p : ℕ) : ℂ :=
  if E.Ord p then atom p (slot t) else 0

lemma ordinary_pulse {E : Curve} (h : ThinSS E) (t : ℝ) :
    Pulse (term E t) (if t = 0 then 1 else 0) := by
  obtain ⟨G,hG,he⟩ := trivial_row h
  have ht (u : ℝ) (hu : 0 < u) : HasSum (eTerm (term E t) (approach 0 u))
      (zLog (slot t + approach 0 u) + G (slot t + approach 0 u)) := by
    have hs := he (slot t + approach 0 u) (by simp [hu])
    rw [Complex.ofReal_one,one_mul] at hs
    apply hs.congr_fun
    intro p
    rw [angular,atom_add,eTerm,term]
    by_cases hp : E.Ord p <;> simp [hp,charE_zero]
    ring
  refine ⟨fun u hu => (ht u hu).summable,?_⟩
  have hg := hG.continuousOn.continuousAt ((open_half _).mem_nhds
    (show (3:ℝ)/4 < (slot t + approach 0 0).re by simp;norm_num))
  have hl := (test_jet (m:=0) (n:=0) le_rfl t 0).add
    (u_limit.mul (hg.tendsto.comp (place_limit t 0)))
  simp only [zero_mul,add_zero,and_true,lead,pow_zero,Nat.factorial_zero,
    Nat.cast_one,one_mul,iteratedDeriv_zero,zero_add,pow_one,Function.comp_apply] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [abel,(ht u hu).tsum_eq,mul_add]

end Boundary

end Degree
