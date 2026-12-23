import Degree.MatrixRow

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Arena
variable {J : Finset Line} {A : Arena} {E : Curve} {F : Completion}

lemma row_null (g : ClassicalData E F) (h : P3 F) (t : ThinSS E)
    (L : J → A.Obs) {i : J} (hs : Summable (signal E L i)) {v : A.Space} (hv : A.legal v) :
    rowObs L i v = 0 := by
  choose H hh hr using (fun j : J => cosine_column g h t (lag i j))
  have he : AnalyticOnNhd ℂ (fun z => abel (signal E L i) z - errorSum L i H z) (half 0) :=
    fun z (hz : 0 < z.re) => (abel_hol hs z hz).sub (error_hol i L hh z hz.le)
  have hq : Quiet (errorSum L i H) := quiet_hol (fun u =>
    (error_hol i L hh _ (by rw [approach_re])).continuousAt)
  refine support_test he ((quiet_abel hs).sub hq) (fun z hz => ?_) hv
  rw [abel,(row_sum L i hh hr hz).tsum_eq,add_sub_cancel_right]

/-- Absolute summability of all rotated slope rows forces each
observer to vanish on every admissible interior germ and arbitrary slots. -/
theorem null_observers (g : ClassicalData E F) (h : P3 F) (t : ThinSS E)
    (L : J → A.Obs) (hs : ∀ i, Summable (signal E L i))
    {v : A.Space} (hv : A.legal v) (i : J) : L i v = 0 := by
  refine path_null (x:=fun i => L i v) (fun j => ?_) i
  have hx := row_null g h t L (hs j) hv
  rw [rowObs,ContinuousLinearMap.sum_apply] at hx
  simpa only [ContinuousLinearMap.smul_apply,smul_eq_mul] using hx

end Arena

end Degree
