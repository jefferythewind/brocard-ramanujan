import Final

/-!
Separate restatement in raw mathematical notation. Neither the weighted
bound nor the classification below takes a height or certificate hypothesis.
-/
set_option autoImplicit false
namespace Audit

theorem height (A B C : ℕ) (ha : 0 < A) (hc : 0 < C) (hb : B = A + C) (hle : C ≤ A)
    (ab : Nat.Coprime A B) (ac : Nat.Coprime A C) (bc : Nat.Coprime B C) :
    Real.log B <
      7/2 * (∑ p ∈ (A*B).primeFactors, Real.log p) +
      2 * (∑ p ∈ (A*B).primeFactors, if (A*B).factorization p = 1 then Real.log p else 0) +
      5 * (∑ p ∈ C.primeFactors, if C.factorization p = 1 then Real.log p else 0) +
      5/2 * (∑ p ∈ C.primeFactors, if C.factorization p = 2 then Real.log p else 0) + 43 :=
  Weighted.sharpened A B C ⟨ha,by omega,hc,hb,hle,ab,ac,bc⟩

theorem brocard (n m : ℕ) :
    n.factorial + 1 = m^2 ↔
      (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) :=
  Weighted.pairs n m

end Audit

#check @Audit.height
#check @Weighted.cutoff
#check @Weighted.indices
#check @Audit.brocard
#print axioms Weighted.spectral
#print axioms Weighted.sharpened
#print axioms Weighted.refined
#print axioms Weighted.weighted
#print axioms Weighted.cutoff
#print axioms Weighted.indices
#print axioms Weighted.pairs
#print axioms Audit.height
#print axioms Audit.brocard
