module
public import Height
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
From the weighted estimate to n < 713000. The proof of the factorial
lower bound uses the nth term of exp(n). We allow a factor n+1 in
the central binomial argument to treat odd n uniformly, as in Tariolle.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Weighted
open Real WeightedReview
variable {n F : ℕ}

lemma primeProduct {s : Finset ℕ} {K : ℕ} (hk : 0 < K)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ K) :
    ∑ p ∈ s, log p ≤ log K := by
  have hsub : s ⊆ K.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1,(hs p hp).2,hk.ne'⟩
  rw [log_nat_eq_sum_factorization]
  calc
    _ ≤ ∑ p ∈ K.primeFactors, log p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro p hp _
      exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ ≤ _ := by
      rw [Finsupp.sum, Nat.support_factorization]
      apply Finset.sum_le_sum
      intro p hp
      have hh := Nat.mem_primeFactors.mp hp
      have hv := hh.1.factorization_pos_of_dvd hh.2.2 hh.2.1
      exact le_mul_of_one_le_left (log_nonneg (by exact_mod_cast hh.1.one_le))
        (by exact_mod_cast (show 1 ≤ K.factorization p from hv))

lemma radicalBound (hf : n.factorial = 4 * F) : logRad F ≤ n * log 4 := by
  have hx : logRad F ≤ log (primorial n) := by
    apply primeProduct (primorial_pos n)
    intro p hp
    obtain ⟨pp,pf,_⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨pp,pp.dvd_primorial_iff.mpr ?_⟩
    apply (pp.dvd_factorial).mp
    rw [hf]
    exact dvd_mul_of_dvd_right pf _
  have hy : (primorial n:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast primorial_le_four_pow n
  have hz := log_le_log (show (0:ℝ) < primorial n by exact_mod_cast primorial_pos n) hy
  rw [log_pow] at hz
  exact hx.trans hz

lemma upperBand (hn : 8 ≤ n) (hf : n.factorial = 4 * F)
    {p : ℕ} (hp : p.Prime) (hj : F.factorization p = 1) : n < 2*p := by
  have hF : F ≠ 0 := by
    rintro rfl
    exact n.factorial_ne_zero (by simpa using hf)
  have val : n.factorial.factorization p = (if p = 2 then 2 else 0) + 1 := by
    rw [hf,Nat.factorization_mul (by decide) hF,Finsupp.add_apply,hj,
      show 4 = 2^2 from rfl,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have mult (k : ℕ) (hk : p*k ≤ n) : k ≤ n.factorial.factorization p := by
    have t := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p*k)) n.factorial_ne_zero).mpr
      (Nat.factorial_dvd_factorial hk) p
    rw [Nat.factorization_factorial_mul hp] at t
    omega
  by_cases h2 : p = 2
  · rw [ite_eq_left h2] at val
    have := mult 4 (by omega)
    omega
  rw [ite_eq_right h2] at val
  by_contra! hsmall
  have := mult 2 (by omega)
  omega

lemma simpleBound (hn : 8 ≤ n) (hf : n.factorial = 4 * F) :
    logExact F 1 ≤ n * log 2 + log ((n:ℝ)+1) := by
  have hpos := Nat.choose_pos (Nat.div_le_self n 2)
  have bx : logExact F 1 ≤ log ((n.choose (n/2)*(n+1):ℕ):ℝ) := by
    rw [logExact, ← Finset.sum_filter]
    apply primeProduct (by positivity)
    intro p h
    obtain ⟨hmem,h1⟩ := Finset.mem_filter.mp h
    obtain ⟨pp,pf,_⟩ := Nat.mem_primeFactors.mp hmem
    have small : p ≤ n := pp.dvd_factorial.mp (by rw [hf]; exact dvd_mul_of_dvd_right pf _)
    have big := upperBand hn hf pp h1
    refine ⟨pp,?_⟩
    by_cases hg : n - n/2 < p
    · exact dvd_mul_of_dvd_left (pp.dvd_choose (by omega) hg small) _
    · exact dvd_mul_of_dvd_right (show p ∣ n+1 from ⟨2,by omega⟩) _
  have hcast : (0:ℝ) < n.choose (n/2) := by exact_mod_cast hpos
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one,log_mul hcast.ne' (by positivity)] at bx
  have hb : (n.choose (n/2):ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n (n/2)
  have hh := log_le_log hcast hb
  rw [log_pow] at hh
  linarith only [bx,hh]

lemma lowerFactorial (hn : 0 < n) : n * log n - (n:ℝ) ≤ log n.factorial := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have ht := log_le_log (div_pos (pow_pos hp n) hq) (pow_div_factorial_le_exp _ hp.le n)
  rw [log_div (pow_pos hp n).ne' hq.ne', log_pow, log_exp] at ht
  linarith

lemma impossible (hn : 713000 ≤ n) (hf : n.factorial = 4*F) :
    7 * logRad F + 4 * logExact F 1 + 104 < log F := by
  have m : (713000:ℝ) ≤ n := by exact_mod_cast hn
  have hn' := Nat.cast_nonneg (α:=ℝ) n
  have hp : 0 < F := by have := n.factorial_pos; omega
  have hl := lowerFactorial (show 0 < n by omega)
  rw [hf,Nat.cast_mul, Nat.cast_ofNat,
    log_mul (by norm_num) (by exact_mod_cast hp.ne')] at hl
  have ht := mul_le_mul_of_nonneg_left (log_le_log (by norm_num) m) hn'
  have slope : (0.00058:ℝ) ≤ log 713000 - 1 - 7 * log 4 - 4 * log 2 := by beal_num
  have hs := mul_le_mul_of_nonneg_left slope hn'
  have htang := log_le_sub_one_of_pos (show (0:ℝ) < ((n:ℝ)+1)/713001 by positivity)
  rw [log_div (by positivity) (by norm_num)] at htang
  have hnlog : log 713001 ≤ 14 := by beal_num
  have h4 : log 4 ≤ 2 := by beal_num
  linarith only [m,hl,ht,hs,htang,hnlog,h4,radicalBound hf,simpleBound (by omega) hf]

theorem consecutive (bound : WeightedGoal) (a : ℕ) (ha : 0 < a) :
    log ((a*(a+1):ℕ):ℝ) < 7*logRad (a*(a+1)) + 4*logExact (a*(a+1)) 1 + 104 := by
  have h := bound a (a+1) 1 ⟨ha,by omega,by omega,rfl,ha,by simp [Nat.coprime_self_add_right],
    by simp,by simp⟩
  rw [show logRad 1 = 0 by simp [logRad]] at h
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have bp : (0:ℝ) < ((a+1:ℕ):ℝ) := by positivity
  rw [Nat.cast_mul,log_mul ap.ne' bp.ne']
  have ab := log_le_log ap (show (a:ℝ) ≤ ((a+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ a)
  linarith only [h,ab]

/-- The elementary part of the proof from the review draft's first target. -/
public theorem cutoff_of_weighted (bound : WeightedGoal) {m : ℕ}
    (h : n.factorial + 1 = m^2) : n < 713000 := by
  by_contra! hn
  have ho : Odd (m^2) := by
    rw [← h,Nat.odd_iff]
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < 2 by decide) (show 2 ≤ n by omega)
    omega
  obtain ⟨a,rfl⟩ := ((Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp ho).exists_bit1
  have eq : n.factorial = 4*(a*(a+1)) := Nat.add_right_cancel (h.trans (by ring))
  have ha : 0 < a := by
    by_contra! nz
    rw [show a = 0 by omega,zero_mul,mul_zero] at eq
    exact n.factorial_ne_zero eq
  exact (lt_asymm (impossible hn eq)) (consecutive bound a ha)

#print axioms cutoff_of_weighted
end Weighted
