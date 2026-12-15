import Classification
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge

/-!
Upstream assembly as in OpenAI's Beal/Main.lean. The proof of Brocard
below goes through the general weighted bound, then the prime-band
comparison, then the external finite certificate.
-/
set_option autoImplicit false
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
namespace Weighted

theorem spectral : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

theorem sharpened : WeightedReview.SharpenedGoal := sharpened_of_global spectral
theorem refined : WeightedReview.RefinedGoal := refined_of_global spectral
theorem weighted : WeightedReview.WeightedGoal := weighted_of_global spectral

theorem cutoff {n m : ℕ} (h : n.factorial + 1 = m^2) : n < 713000 :=
  cutoff_of_weighted weighted h

theorem indices (n : ℕ) :
    (∃ m : ℕ, n.factorial + 1 = m^2) ↔ n = 4 ∨ n = 5 ∨ n = 7 :=
  indices_of_weighted weighted n

theorem pairs (n m : ℕ) :
    n.factorial + 1 = m^2 ↔
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) :=
  pairs_of_weighted weighted n m

end Weighted
