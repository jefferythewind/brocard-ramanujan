module
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Jets.Peel
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import all Rates
import all Gap
import all Places
public import Targets
public import OAI.NumberTheory.Beal.Cyclic.Global
public import OAI.NumberTheory.Beal.Cyclic.Local

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Weighted
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

open WeightedReview
def mass (N : ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ N.primeFactors, f (N.factorization p) * log p

lemma sumMass (N : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    HasPrimeSum (fun p => f (N.factorization p.val)) (mass N f) := by
  refine ⟨(N.factorization.hasFiniteSupport.comp (g:=f) hf).comp_of_injective
    (g:=fun p : Nat.Primes => p.val) Subtype.val_injective, ?_⟩
  unfold primeSum mass
  refine (finsum_subtype_eq_finsum_cond (f:=fun p => f (N.factorization p) * log p)
      Nat.Prime).trans (finsum_cond_eq_sum_of_cond_iff _ ?_)
  intro p hp
  have ne : N.factorization p ≠ 0 := by
    intro hz
    simp [hz,hf] at hp
  exact iff_of_true (by by_contra hn; exact ne (Nat.factorization_eq_zero_of_not_prime N hn))
    (Finsupp.mem_support_iff.mpr ne)

lemma sumRad (N : ℕ) :
    HasPrimeSum (fun p => if N.factorization p.val = 0 then (0:ℝ) else 1) (logRad N) := by
  have h := sumMass N (fun j => if j = 0 then 0 else 1) (by simp)
  have e : mass N (fun j => if j = 0 then 0 else 1) = logRad N := by
    apply Finset.sum_congr rfl
    intro p hp
    have hn : N.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    simp [hn]
  rwa [e] at h

lemma sumExact (N j : ℕ) (hj : 0 < j) :
    HasPrimeSum (fun p => if N.factorization p.val = j then (1:ℝ) else 0) (logExact N j) := by
  have h := sumMass N (fun k => if k = j then 1 else 0) (by simp [hj.ne])
  have e : mass N (fun k => if k = j then 1 else 0) = logExact N j := by
    apply Finset.sum_congr rfl
    intro p _
    simp [ite_mul]
  rwa [e] at h

lemma sumFee : HasPrimeSum fee (2 * log 2 + 9/4 * log 3) :=
  (HasPrimeSum.two.const_mul _).add (HasPrimeSum.three.const_mul _)

lemma sumCharge (C : ℕ) : HasPrimeSum (fun p => charge (C.factorization p.val))
    (2/3 * logExact C 1 + 1/3 * logExact C 2) := by
  apply (((sumExact C 1 (by decide)).const_mul (2/3)).add
    ((sumExact C 2 (by decide)).const_mul (1/3))).congr
  intro p
  unfold charge
  split_ifs <;> norm_num
  omega

lemma fin (A B C : ℕ) : (credit A B C).HasFiniteSupport :=
  ((((sumMass A (earn true) rfl).add
    (sumMass B (earn false) rfl)).sub (sumCharge C)).sub sumFee).fin

def scoreTotal (F C : ℕ) : ℝ :=
  7/15 * log F - 14/15 * logRad F - 8/15 * logExact F 1 -
    2 * (2/3 * logExact C 1 + 1/3 * logExact C 2) - 2 * (2 * log 2 + 9/4 * log 3)

theorem joint {A B C : ℕ} (h : PrimitiveSum A B C) :
    primeSum (credit A B C) + primeSum (credit B A C) = scoreTotal (A*B) C := by
  have lhs : HasPrimeSum (fun p => credit A B C p + credit B A C p)
      (primeSum (credit A B C) + primeSum (credit B A C)) :=
    HasPrimeSum.add ⟨fin A B C,rfl⟩ ⟨fin B A C,rfl⟩
  rw [← lhs.eq]
  have rhs := (((((HasPrimeSum.factorization (A*B)).const_mul (7/15)).sub
    ((sumRad (A*B)).const_mul (14/15))).sub
    ((sumExact (A*B) 1 (by decide)).const_mul (8/15))).sub
    ((sumCharge C).const_mul 2)).sub (sumFee.const_mul 2)
  apply (rhs.congr (g:=fun p => credit A B C p + credit B A C p) ?_).eq
  intro p
  rw [Nat.factorization_mul h.a_pos.ne' h.b_pos.ne',Finsupp.add_apply]
  unfold credit
  by_cases pa : p.val ∣ A
  · have zb : B.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun pb => p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa pb))
    rw [zb,add_zero,show earn true 0 = 0 from rfl, show earn false 0 = 0 from rfl]
    linarith only [pair (A.factorization p.val)]
  · rw [Nat.factorization_eq_zero_of_not_dvd pa,zero_add,show earn true 0 = 0 from rfl,
      show earn false 0 = 0 from rfl]
    linarith only [pair (B.factorization p.val)]

end Weighted
