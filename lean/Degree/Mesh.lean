import Degree.Affine
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

open Real

/-- Order strictly above all sums of two slopes. -/
def gridSize (J : Finset Line) := 2 * J.sup Line.a + 1

lemma grid_pos (J : Finset Line) : 0 < gridSize J := Nat.succ_pos _

lemma grid_lt {J : Finset Line} (i : J) : i.val.a < gridSize J := by
  have h := le_sup (f:=Line.a) i.property
  unfold gridSize
  omega

lemma pair_lt {J : Finset Line} (i j : J) : i.val.a + j.val.a < gridSize J := by
  have h := le_sup (f:=Line.a) i.property
  have h' := le_sup (f:=Line.a) j.property
  unfold gridSize
  omega

def root (D : ℕ) : Circle := Circle.exp (2*π/D)

def mesh (D k : ℕ) : Circle := root D ^ k

lemma circle_pow (z : Circle) (k : ℕ) : ((z^k:Circle):ℂ) = (z:ℂ)^k :=
  map_pow Circle.coeHom z k

lemma circle_conj (z : Circle) (k : ℕ) :
    (z:ℂ)^k * conj ((z:ℂ)^k) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,Circle.norm_coe,one_pow,one_pow,
    Complex.ofReal_one]

lemma root_pow (D k : ℕ) : (root D:ℂ)^k = (Circle.exp (k*(2*π/D)):ℂ) :=
  cis_pow _ _

lemma root_primitive {D a : ℕ} (ha : 0 < a) (hd : a < D) : (root D:ℂ)^a ≠ 1 := by
  intro he
  rw [root_pow] at he
  have hz := Circle.ext (y:=Circle.exp 0) (by simpa using he :
    (Circle.exp (a*(2*π/D)):ℂ) = (Circle.exp 0:ℂ))
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp hz
  have hp := pi_pos
  have h1 : (0:ℝ) < a := by exact_mod_cast ha
  have h2 : (a:ℝ) < D := by exact_mod_cast hd
  have hD := h1.trans h2
  have hm' : (a:ℝ) = m * (D:ℝ) := by
    field_simp at hm
    apply mul_right_cancel₀ hp.ne'
    linarith
  have h0 : 0 < (m:ℝ) := pos_of_mul_pos_left (hm' ▸ h1) hD.le
  have h3 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by exact_mod_cast h0)
  exact h2.not_ge (hm' ▸ le_mul_of_one_le_left hD.le h3)

lemma mesh_mode {D a : ℕ} (ha : 0 < a) (hd : a < D) :
    (∑ k ∈ range D, (mesh D k:ℂ)^a) = 0 := by
  have hD := ha.trans hd
  have he : (root D:ℂ)^D = 1 := by
    rw [root_pow,mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0),Circle.exp_two_pi,Circle.coe_one]
  apply (mul_eq_zero.mp (show (∑ k ∈ range D, (mesh D k:ℂ)^a) *
    ((root D:ℂ)^a - 1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr (root_primitive ha hd))
  simp_rw [mesh,circle_pow,show ∀ k : ℕ, ((root D:ℂ)^k)^a = ((root D:ℂ)^a)^k from
    fun k => by rw [← pow_mul,mul_comm k,pow_mul]]
  rw [geom_sum_mul,← pow_mul,mul_comm a,pow_mul,he,one_pow,sub_self]

end Degree
