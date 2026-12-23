import Degree.Frame

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- The retained harmonics involve primes in the frozen portion only. -/
def Holds (U : Finset Pair) (a : ℕ) := ∀ u ∈ U, u.1 < a

lemma Holds.mono {U : Finset Pair} {a b : ℕ} (h : Holds U a) (ha : a ≤ b) :
    Holds U b := fun u hu => (h u hu).trans_le ha

lemma holds_above (U : Finset Pair) : Holds U (U.sup Prod.fst + 1) :=
  fun _ hu => Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hu)

namespace Arena

variable {A : Arena} {E : Curve} {F : Completion} {U : Finset Pair} {J : Finset Line}
  {e a b : ℕ} {α δ : ℝ} {Γ : A.Rims α}

lemma frame_dep (A : Arena) (E : Curve) (J : Finset Line) (e : ℕ)
    (hu : Holds U b) : Depends (band E 0 b) (A.frame E J e U b) := by
  have hc := A.chosen_dep E J e 0 b
  constructor
  · exact continuous_pi (fun j => (continuous_const.add (continuous_finset_sum _
      fun u h => (A.harmonic_dep E j.val e u (hu u h)).cont)).add
      ((continuous_apply j).comp hc.cont))
  · intro x y he
    funext j
    rw [frame,frame,hc.same x y he]
    exact congrArg (fun v => _ + v + _) (sum_congr rfl (fun u h =>
      (A.harmonic_dep E j.val e u (hu u h)).same x y he))

lemma fill (A : Arena) (E : Curve) (J : Finset Line) (e : ℕ)
    (hu : Holds U a) (hab : a ≤ b) (y : Dials) :
    ∃ x, A.frame E J e U b x = A.frame E J e U a 1 + A.chosen E J e a b y := by
  let P := band E a b
  let x := patch P (fun p => y p.val) 1
  have he : A.frame E J e U a x = A.frame E J e U a 1 :=
    (A.frame_dep E J e hu).same x 1 fun _ hp => patch_off _ _ (disjoint_left.mp band_disjoint hp)
  refine ⟨x,?_⟩
  rw [← he]
  have hc : A.chosen E J e 0 b x =
      A.chosen E J e 0 a x + A.chosen E J e a b y := by
    rw [chosen,band_join (Nat.zero_le a) hab,sum_union band_disjoint]
    exact congrArg (_ + ·) (sum_congr rfl (fun p h => by simp [x,P,patch,h]))
  funext j
  simp only [frame,hc,Pi.add_apply,add_assoc]

theorem fill_close (g : ClassicalData E F) (h : P3 F) (t : ThinSS E)
    (ha : 3/4 < A.K.lo) (hu : Holds U a) (hs : Γ.small E J (δ^2) a)
    {v : A.Vectors J} (hv : A.admissible v) (hd : 0 < δ) (e : ℕ) :
    ∃ b, a < b ∧ ∃ x, ‖A.frame E J e U b x - v‖ < 2*δ := by
  have ht : A.admissible (v - A.frame E J e U a 1) :=
    fun j => (hv j).sub (frame_aim t ha J e U a 1 j)
  obtain ⟨b,hb,y,hy⟩ := rounded_band g h t ht hd hs e
  obtain ⟨x,hx⟩ := A.fill E J e hu hb.le y
  refine ⟨b,hb,x,?_⟩
  rw [hx,show ∀ a b c : A.Vectors J, a+b-c = b-(c-a) by intros; abel]
  exact hy

end Arena

end Degree
