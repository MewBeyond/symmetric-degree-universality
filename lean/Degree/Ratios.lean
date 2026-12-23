import Degree.LagLift

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- A difference of canonical logarithms, with no reduction modulo periods. -/
def ratio (E : Curve) (d : ℕ) (s : ℂ) := raw E d s - raw E (d-1) s

lemma ratio_id (E : Curve) {d : ℕ} (hd : 1 < d) (s : ℂ) :
    ratio E d s = center E d s - center E (d-1) s + 2*drift E s := by
  unfold ratio center dim
  rw [Nat.cast_sub (show 1 ≤ d by omega)]
  push_cast
  ring

lemma ratio_hol {E : Curve} (h : SmoothPrime E) {d : ℕ} (hd : 1 < d) :
    DifferentiableOn ℂ (ratio E d) (half (1/2)) :=
  (raw_hol h (by omega)).sub (raw_hol h (by omega))

namespace Arena
variable {E : Curve} {A : Arena} {J : Finset Line}
  {v : A.Vectors J} {ε : ℝ} {n : ℕ}

def correction (A : Arena) (E : Curve) := (2:ℂ) • A.read (drift E)

lemma correction_aim (ha : 1/2 < A.K.lo) (E : Curve) : A.aim (A.correction E) :=
  (aim_read (seen ha (drift_hol E)) (drift_symm E)).scale (c:=2) (by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one])

lemma ratio_diff (h : SmoothPrime E) (ha : 1/2 < A.K.lo) (j : J) (hn : 1 < j.val.eval n) :
    A.read (ratio E (j.val.index n)) =
    A.centered E (extended J) n (frontIndex j) -
    A.centered E (extended J) n (backIndex j) + A.correction E := by
  have hd : 1 < j.val.index n := by unfold Line.index;omega
  have ht := (prev_index j.val n).mpr (by omega)
  have hi : j.val.index n - 1 = j.val.prev.index n := by omega
  have h1 := seen ha (center_hol h (show 0 < j.val.index n by omega))
  have h2 := seen ha (center_hol h (show 0 < j.val.index n-1 by omega))
  have h3 := seen ha (drift_hol E)
  rw [show ratio E (j.val.index n) = _ from funext (ratio_id E hd),
    read_add (h1.sub h2) (h3.mul 2),read_sub h1 h2,read_mul h3,hi]
  rfl

lemma ratio_all (h : SmoothPrime E) (ha : 1/2 < A.K.lo)
    (hn : ∀ j : J, 1 < j.val.eval n)
    (hh : A.near E (A.increments v (A.correction E)) (ε/2) n) (j : J) :
    ‖A.read (ratio E (j.val.index n)) - v j‖ < ε := by
  let X := A.centered E (extended J) n
  let Y := A.increments v (A.correction E)
  have hb (i) : ‖X i - Y i‖ < ε/2 :=
    (norm_le_pi_norm (X-Y) i).trans_lt hh
  rw [ratio_diff h ha j (hn j)]
  have he : X (frontIndex j) - X (backIndex j) + A.correction E - v j =
      (X (frontIndex j) - Y (frontIndex j)) - (X (backIndex j) - Y (backIndex j)) := by
    have hw : v j - A.correction E = Y (frontIndex j) - Y (backIndex j) :=
      (increment_diff j).symm
    rw [show v j = Y (frontIndex j)-Y (backIndex j)+A.correction E from sub_eq_iff_eq_add.mp hw]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans_lt (by linarith [hb (frontIndex j),hb (backIndex j)])

end Arena

end Degree
