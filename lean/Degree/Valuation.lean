import Degree.Place

noncomputable section

open Finset Filter
open scoped ComplexConjugate
open scoped Topology BigOperators Classical

namespace Degree

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Places

/-- The place argument after clearing denominators. At the selected place
one root is a unit, the other has the valuation of the rational prime. -/
lemma distinguish {ι : Type} [Fintype ι] {E : Curve} {p : ι → ℕ}
    (hinj : Function.Injective p) (ho : ∀ i, E.Ord (p i))
    (A B : ι → Integers) (hs : ∀ i, A i + B i = E.tr (p i))
    (hm : ∀ i, A i * B i = p i) (k : ι → ℕ)
    (he : ∏ i, A i ^ k i = ∏ i, B i ^ k i) (i : ι) : k i = 0 := by
  by_contra hx
  have hp := (ho i).1.1
  obtain ⟨Q, hq, hc⟩ := above hp
  haveI : Q.IsPrime := hq
  have hloc (j : ι) : A j ∈ Q ∨ B j ∈ Q ↔ i = j := by
    rw [← hq.mul_mem_iff_mem_or_mem, hm, ← Int.cast_natCast, hc, Int.natCast_dvd_natCast,
      Nat.prime_dvd_prime_iff_eq hp (ho j).1.1, hinj.eq_iff]
  have detect (f g : ι → Integers) (hn : ∀ j, f j ∈ Q → i = j)
      (hl : ∏ j, f j ^ k j = ∏ j, g j ^ k j) (hg : g i ∈ Q) : f i ∈ Q := by
    have hmem : ∏ j, f j ^ k j ∈ Q := by
      rw [hl, Ideal.IsPrime.prod_mem_iff]
      exact ⟨i,mem_univ _,Q.pow_mem_of_mem hg _ (Nat.pos_of_ne_zero hx)⟩
    obtain ⟨j,_,hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    have hu := hq.mem_of_pow_mem _ hj
    rwa [hn j hu]
  apply (ho i).unit
  rw [← hc, ← hs]
  rcases (hloc i).mpr rfl with h | h
  · exact Q.add_mem h (detect B A (fun j u => (hloc j).mp (.inr u)) he.symm h)
  · exact Q.add_mem (detect A B (fun j u => (hloc j).mp (.inl u)) he h) h

lemma roots {E : Curve} {p : ℕ} (h : E.Good p) (n : ℤ) :
    ∃ A B : Integers, A + B = E.tr p ∧ A * B = p ∧
    cis (4 * E.θ p) ^ n * (B : ℂ)^(2*n.natAbs) = (A : ℂ)^(2*n.natAbs) := by
  let x : ℂ := (Real.sqrt p : ℝ) * cis (E.θ p)
  let y : ℂ := (Real.sqrt p : ℝ) * cis (-E.θ p)
  have hxy : x + y = E.tr p := by
    dsimp [x,y]
    rw [cis_neg, ← mul_add, Complex.add_conj, cis_re, ← Complex.ofReal_intCast (E.tr p), h.trace]
    push_cast
    ring
  have hp : x * y = p := by
    dsimp [x,y]
    rw [mul_mul_mul_comm, ← cis_add, add_neg_cancel, cis_zero, mul_one, ← Complex.ofReal_mul,
      ← sq, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  obtain ⟨A,B,hs,hm,ha,hb⟩ := integral_pair hxy hp
  have hrot : cis (4 * E.θ p) * y^2 = x^2 := by
    dsimp [x,y]
    rw [mul_pow, mul_pow, cis_pow, cis_pow, mul_left_comm, ← cis_add]
    push_cast
    ring_nf
  cases n with
  | ofNat n =>
    refine ⟨A,B,hs,hm,?_⟩
    rw [ha,hb]
    change cis _ ^ (n:ℤ) * y ^ (2*n) = x ^ (2*n)
    rw [zpow_natCast, pow_mul,pow_mul, ← mul_pow, hrot]
  | negSucc n =>
    refine ⟨B,A,(add_comm _ _).trans hs,(mul_comm _ _).trans hm,?_⟩
    rw [ha,hb,zpow_negSucc, Int.natAbs_negSucc, pow_mul, pow_mul, ← hrot, mul_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ (cis_ne _))]

end Places

/-- Multiplicative independence on any finite set of ordinary primes. -/
theorem rotation_independent {ι : Type} [Fintype ι] {E : Curve} {p : ι → ℕ}
    (hinj : Function.Injective p) (ho : ∀ i, E.Ord (p i))
    (n : ι → ℤ) (h : ∏ i, cis (4 * E.θ (p i)) ^ n i = 1) : n = 0 := by
  choose A B hs hm hv using fun i => Places.roots (ho i).1 (n i)
  have he : ∏ i, A i ^ (2*(n i).natAbs) = ∏ i, B i ^ (2*(n i).natAbs) := by
    apply (show Function.Injective Places.Integers.val from fun _ _ => Subtype.ext)
    simp only [map_prod,map_pow,Subalgebra.val_apply]
    simp_rw [← hv]
    rw [prod_mul_distrib, h, one_mul]
  funext i
  have hk := Places.distinguish hinj ho A B hs hm (fun i => 2*(n i).natAbs) he i
  change n i = 0
  omega

end Degree
