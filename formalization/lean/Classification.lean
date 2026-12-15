import Factorial
import KernelSmall

/-!
The only import from Tariolle is KernelSmall and its finite-certificate
dependencies. The upper bound below follows from our WeightedGoal.
-/
set_option autoImplicit false
namespace Weighted

theorem indices_of_weighted (bound : WeightedReview.WeightedGoal) (n : ℕ) :
    (∃ m : ℕ, n.factorial + 1 = m^2) ↔ n = 4 ∨ n = 5 ∨ n = 7 := by
  constructor
  · rintro ⟨m, hm⟩
    have h := cutoff_of_weighted bound hm
    exact BrocardKernel.finite (by omega) hm
  · rintro (rfl|rfl|rfl)
    · exact ⟨5,by decide +kernel⟩
    · exact ⟨11,by decide +kernel⟩
    · exact ⟨71,by decide +kernel⟩

theorem pairs_of_weighted (bound : WeightedReview.WeightedGoal) (n m : ℕ) :
    n.factorial + 1 = m^2 ↔
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) := by
  constructor
  · intro h
    rcases (indices_of_weighted bound n).mp ⟨m,h⟩ with rfl|rfl|rfl
    · exact .inl ⟨rfl, Nat.pow_left_injective (by decide : 2 ≠ 0)
        (h.symm.trans (by decide +kernel))⟩
    · exact .inr (.inl ⟨rfl,Nat.pow_left_injective (by decide : 2 ≠ 0)
        (h.symm.trans (by decide +kernel))⟩)
    · exact .inr (.inr ⟨rfl,Nat.pow_left_injective (by decide : 2 ≠ 0)
        (h.symm.trans (by decide +kernel))⟩)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

#print axioms pairs_of_weighted
end Weighted
