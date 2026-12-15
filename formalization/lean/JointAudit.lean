import TwoPoint
import Audit

/-! Additional proof using a two-point family in a single cyclic comparison. -/
set_option autoImplicit false
open Real WeightedReview

namespace JointAudit

theorem paired (A B C : ℕ) (h : Inputs A B C) :
    log B < 7/2 * logRad (A*B) + 2 * logExact (A*B) 1 +
      5 * logExact C 1 + 5/2 * logExact C 2 + 48 :=
  Weighted.paired_of_global Weighted.spectral A B C h

theorem original : WeightedGoal := by
  intro A B C h
  linarith only [paired A B C h, Weighted.charge_le_rad C]

theorem cutoff {n m : ℕ} (h : n.factorial + 1 = m^2) : n < 713000 :=
  Weighted.cutoff_of_weighted original h

theorem pairs (n m : ℕ) :
    n.factorial + 1 = m^2 ↔
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) :=
  Weighted.pairs_of_weighted original n m

#check @paired
#check @pairs
#print axioms paired
#print axioms original
#print axioms cutoff
#print axioms pairs
end JointAudit
