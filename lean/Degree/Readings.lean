import Degree.NoAtoms
import Degree.Ratios

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

lemma carrier_jump {x : ℝ} (h : sin x ≠ 0) :
    carrier x * (cis x - cis (-x)) = 2*cis x := by
  have he : cis x - cis (-x) = (sin x:ℂ) * (2*Complex.I) := by
    apply Complex.ext <;> simp [-Complex.ofReal_sin]
    ring
  rw [he,← mul_assoc,carrier_mul _ h]
  linear_combination -2*(cis x) * Complex.I_sq

lemma offset_jump (j : Line) (e : ℕ) {x : ℝ} (h : sin x ≠ 0) :
    ‖offset j e x - offset j.prev e x‖ = 2 := by
  let t := (2*(j.eval e:ℝ)-1)*x
  have he : j.prev.eval e = j.eval e-1 := by
    unfold Line.prev Line.eval
    dsimp
    ring
  rw [offset,offset,he,Int.cast_sub,Int.cast_one,
    show 2*(j.eval e:ℝ)*x = x+t by dsimp [t]; ring,
    show 2*((j.eval e:ℝ)-1)*x = -x+t by dsimp [t]; ring,
    cis_add,cis_add,← mul_sub,← sub_mul,← mul_assoc,carrier_jump h,
    norm_mul,norm_mul,norm_cis,norm_cis,mul_one,mul_one]
  norm_num

namespace Arena
variable {J : Finset Line}

def coordinate (A : Arena) (E : Curve) (e : ℕ) (j : J) : A.Channel E J e where
  L := ContinuousLinearMap.proj j
  a := j.val.a
  pos := j.val.pos
  coef p := offset j.val e (E.θ p)
  substantial _ ho := by
    rw [offset,norm_mul,norm_cis,mul_one]
    exact carrier_ge_one (by simpa using (ho.harmonic (r:=1) (by decide)).1)
  tone _ _ _ := rfl
  symmetry _ h := h j

def differences (A : Arena) (j : J) : A.Vectors (extended J) →L[ℝ] A.Space where
  toFun v := v (frontIndex j) - v (backIndex j)
  map_add' _ _ := by simp only [Pi.add_apply,add_sub_add_comm]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_sub,RingHom.id_apply]
  cont := (continuous_apply _).sub (continuous_apply _)

def consecutive (A : Arena) (E : Curve) (e : ℕ) (j : J) :
    A.Channel E (extended J) e where
  L := A.differences j
  a := j.val.a
  pos := j.val.pos
  coef p := offset j.val e (E.θ p) - offset j.val.prev e (E.θ p)
  substantial p ho := by
    rw [offset_jump _ _ (show sin (E.θ p) ≠ 0 by simpa using (ho.harmonic (r:=1) (by decide)).1)]
    norm_num
  tone p _ z := by
    change phase j.val e (E.θ p) z • A.basisWave p -
      phase j.val.prev e (E.θ p) z • A.basisWave p = _
    rw [sub_mul,Complex.sub_re,sub_smul]
    rfl
  symmetry _ h := by
    exact reflect_sub (h (frontIndex j)) (h (backIndex j))

end Arena

end Degree
