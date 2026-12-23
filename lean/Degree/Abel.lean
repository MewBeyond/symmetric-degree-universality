import Mathlib.Analysis.Normed.Group.Tannery
import Degree.SupportTest

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

lemma abel_bound {x : ℝ} {z : ℂ} (hz : x ≤ z.re) (p : ℕ) :
    x * (log p * ‖atom p z‖) ≤ 1 := by
  have h := log_natCast_nonneg p
  rw [atom_exp_norm,← mul_assoc,mul_neg,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),one_mul]
  exact (mul_le_mul_of_nonneg_left hz h |>.trans
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
      (add_one_le_exp (log p * z.re)))) |>.trans' (mul_comm _ _).le

def abel (r : ℕ → ℂ) (s : ℂ) := ∑' p, eTerm r s p

variable {r : ℕ → ℂ}

lemma eTerm_cost {x : ℝ} {z : ℂ} (hz : x ≤ z.re) (p : ℕ) :
    x * ‖eTerm r z p‖ ≤ ‖r p‖ := by
  rw [eTerm,norm_mul,norm_mul,Complex.norm_real,norm_of_nonneg (log_natCast_nonneg p),
    mul_assoc ‖r p‖,mul_left_comm]
  exact mul_le_of_le_one_right (norm_nonneg _) (abel_bound hz _)

lemma abel_normal (h : Summable r) : Normal 0 (fun p z => eTerm r z p) := by
  intro σ _ hs _
  refine ⟨_,h.norm.div_const σ,fun p s hz _ => ?_⟩
  rw [le_div_iff₀ hs,mul_comm]
  exact eTerm_cost hz p

lemma abel_hol (h : Summable r) : AnalyticOnNhd ℂ (abel r) (half 0) :=
  ((abel_normal h).hol fun p => (differentiableOn_const _).mul
    (atom_entire p).differentiableOn).analyticOnNhd (open_half _)

lemma quiet_abel (h : Summable r) : Quiet (abel r) := by
  intro t
  let f (u : ℝ) (p : ℕ) := (u:ℂ) * eTerm r (approach t u) p
  have hu (p : ℕ) : Tendsto (fun u => f u p) (𝓝[>] 0) (𝓝 ((fun _ => (0:ℂ)) p)) := by
    have hp := ((atom_entire p).continuous.tendsto _).comp (approach_lim t)
    simpa only [zero_mul,Function.comp_def] using
      u_limit.mul (hp.const_mul (r p * (log p:ℝ)))
  have hd : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ p, ‖f u p‖ ≤ ‖r p‖ := by
    filter_upwards [self_mem_nhdsWithin] with u hu p
    have hp : 0 < u := hu
    unfold f
    rw [norm_mul,Complex.norm_real,norm_of_nonneg hp.le]
    exact eTerm_cost (approach_re _ _).ge _
  simpa only [f,tsum_mul_left,tsum_zero] using
    tendsto_tsum_of_dominated_convergence (g:=fun _ => (0:ℂ)) h.norm hu hd

end Degree
