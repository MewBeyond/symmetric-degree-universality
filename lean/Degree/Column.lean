import Degree.Observer
import Degree.ReadSeries
import Degree.PathWeight

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

namespace Arena

def basisWave (A : Arena) (p : ℕ) := A.read (atom p)

variable {E : Curve} {j : ℤ} {z : ℂ}

lemma column_normal (E : Curve) (j : ℤ) (hz : 1 < z.re) :
    Normal 0 (fun p s => (angular E (lagCos j) p * atom p z) * atom p s) := by
  intro σ _ hσ _
  refine ⟨_,cost_sum hz,fun p s hs _ => ?_⟩
  dsimp only [angular]
  split
  next h =>
    simp only [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg (log_natCast_nonneg p),
      costSeq,atom_norm h.1.1.pos z]
    have hi := mul_le_of_le_one_right (a:=|lagCos j (E.θ p)| * log p*(p:ℝ)^(-z.re))
      (by have := log_natCast_nonneg p; positivity)
      (atom_small h.1.1.two_le (hσ.trans_le hs)).le
    exact hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (log_natCast_nonneg _) (abs_cos_le_one _)) (by positivity))
  next => simpa using cost_nonneg z.re p

lemma column (A : Arena) (E : Curve) (j : ℤ) (hz : 1 < z.re)
    {H : ℂ → ℂ} {c : ℝ} (hh : DifferentiableOn ℂ H (half (3/4)))
    (hr : ∀ w : ℂ, 1 < w.re → HasSum (fun p => angular E (lagCos j) p * atom p w)
      ((c:ℂ)*zLog w + H w)) :
    HasSum (fun p => (angular E (lagCos j) p * atom p z) • A.basisWave p)
      ((c:ℂ) • A.shiftRead zLog z + A.shiftRead H z) := by
  have ha : 0 < A.K.lo := by linarith [A.K.low]
  have hb (s : ℂ) (hs : s ∈ half 0) : 1 < (s+z).re := by
    rw [Complex.add_re]; exact hz.trans_le (le_add_of_nonneg_left (show 0 < s.re from hs).le)
  have hy : A.visible (fun s => zLog (s+z)) :=
    visible_iff.mpr fun s hs =>
      (zLog_analytic (hb _ (A.inside ha hs))).comp
        (f:=fun s => s+z) (analyticAt_id.add analyticAt_const)
  have hv : A.visible (fun s => H (s+z)) :=
    visible_iff.mpr fun s hs =>
      (hh.analyticOnNhd (open_half _) _ (show 3/4 < (s+z).re by
        linarith [hb _ (A.inside ha hs)])).comp (f:=fun s => s+z)
          (analyticAt_id.add analyticAt_const)
  have hs := A.read_series ha (column_normal E j hz)
    (fun p => (differentiableOn_const _).mul (atom_entire p).differentiableOn)
  have eqn : A.read (fun s => c*zLog (s+z) + H (s+z)) =
      A.read (fun s => ∑' p, (angular E (lagCos j) p * atom p z) * atom p s) := by
    apply read_germ ((hy.mul _).add hv)
    intro s h
    filter_upwards [(open_half _).mem_nhds (A.inside ha h)] with u hu
    rw [← (hr _ (hb u hu)).tsum_eq]
    exact tsum_congr fun p => by rw [atom_add]; ring
  rw [← eqn,read_add (hy.mul _) hv,read_mul hy] at hs
  exact hs.congr_fun (fun p => (read_mul (A.all_seen (atom_entire p)) _).symm)

end Arena

end Degree
