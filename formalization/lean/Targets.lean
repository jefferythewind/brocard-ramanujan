module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-! The two original review targets use explicit finite sums over prime factors. -/
@[expose] public section
set_option autoImplicit false

namespace WeightedReview
noncomputable section

/-- Logarithm of the product of all distinct prime factors. -/
def logRad (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, Real.log (p : ℝ)

/-- Logarithm of the product of primes of multiplicity exactly j, for j positive. -/
def logExact (n j : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, if n.factorization p = j then Real.log (p : ℝ) else 0

def Inputs (A B C : ℕ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ B = A + C ∧ C ≤ A ∧
  Nat.Coprime A B ∧ Nat.Coprime A C ∧ Nat.Coprime B C

/-- Review target (1). -/
def WeightedGoal : Prop :=
  ∀ A B C : ℕ, Inputs A B C →
    Real.log (B : ℝ) < 7 / 2 * logRad (A * B) + 2 * logExact (A * B) 1
      + 5 * logRad C + 52

/-- Review target (7). -/
def RefinedGoal : Prop :=
  ∀ A B C : ℕ, Inputs A B C →
    Real.log (B : ℝ) < 7 / 2 * logRad (A * B) + 2 * logExact (A * B) 1
      + 5 * logExact C 1 + 5 / 2 * logExact C 2 + 52


def SharpenedGoal : Prop :=
  ∀ A B C : ℕ, Inputs A B C →
    Real.log (B : ℝ) < 7 / 2 * logRad (A * B) + 2 * logExact (A * B) 1
      + 5 * logExact C 1 + 5 / 2 * logExact C 2 + 43

end
end WeightedReview
