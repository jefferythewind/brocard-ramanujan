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
import all Summation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Weighted
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

open WeightedReview

/-- Two separate one-point applications allow an envelope of size 2 each.
The real-place estimate is the sharper concavity bound in DegreeSix.arch. -/
lemma oriented (hg : Global Shape.Local) {A B C : ℕ} (h : PrimitiveSum A B C)
    (ht : 30 ≤ logHt A B C) :
    primeSum (credit A B C) ≤ logHt A B C / 3 + 1.64 := by
  obtain ⟨X,Y,hX,hY,hd⟩ := signed h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω,hω⟩ := hex.exists_root Qbar
  obtain ⟨R,card,mem,stable,avoid⟩ := envelope ω hx hy
    (by have := h.a_pos; omega) (by have := h.b_pos; omega) (by have := h.c_pos; omega)
  have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  have cmp := hg hex ω R (fun _ : Unit => y+x) (fun _ => y-x) 3
    (log 2 + logHt A B C / 3) (credit A B C) cap hω stable avoid
    (fun _ => mem) (by norm_num) (fin A B C) hc.fin
  have hh : primeSum (credit A B C) ≤ log 2 + logHt A B C / 3 + hex.delta +
      max 0 (log ((hex.n:ℝ)*R.card/2) + budget 3) := by
    apply cmp
    · intro _ σ
      rw [map_add,map_sub]
      exact arch h hX hY hd (by rw [← map_pow,hx,map_intCast])
        (by rw [← map_pow,hy,map_intCast])
    · intro p σ
      simp only [map_add,map_sub]
      refine ⟨fun _ => credit A B C p - hex.padMin (σ y + σ x) (σ y - σ x), ?_, by simp⟩
      intro _
      exact place h hX hY hd (by rw [← map_pow,hx,map_intCast])
        (by rw [← map_pow,hy,map_intCast])
    · rw [hc.eq]
      linarith [log_pos (by norm_num : (1:ℝ) < 2)]
  rw [card,show (hex.n:ℝ) * ((2:ℕ):ℝ) / 2 = 3 by norm_num [n]] at hh
  have overhead : log 2 + hex.delta + max 0 (log 3 + budget 3) ≤ 1.64 := by
    simp only [delta,e,budget]
    beal_num
  linarith only [hh,overhead]

public lemma logRad_nn (a : ℕ) : 0 ≤ logRad a := by
  refine Finset.sum_nonneg ?_
  intro p hp
  exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)

public lemma logExact_nn (a j : ℕ) : 0 ≤ logExact a j := by
  refine Finset.sum_nonneg ?_
  intro p hp
  split
  · exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
  · exact le_rfl

lemma product_size {A B C : ℕ} (h : Inputs A B C) :
    2 * log B - log 2 ≤ log ((A*B:ℕ):ℝ) := by
  obtain ⟨ha,hb,_,he,hc,_⟩ := h
  have hp : (0:ℝ) < A := by exact_mod_cast ha
  have hq : (0:ℝ) < B := by exact_mod_cast hb
  have h2 : (B:ℝ) ≤ 2 * A := by exact_mod_cast (show B ≤ 2*A by omega)
  have hlog := log_le_log hq h2
  rw [log_mul (by norm_num) hp.ne'] at hlog
  rw [Nat.cast_mul, log_mul hp.ne' hq.ne']
  linarith

/-- The numerical bound for variable gaps with explicit constant 43. -/
public theorem sharpened_of_global (hg : Global Shape.Local) : SharpenedGoal := by
  intro A B C h
  by_cases h30 : 30 ≤ log B
  · have ht : logHt A B C = log B := by
      unfold logHt
      have := h.2.2.2.1
      rw [show max A (max B C) = B by omega]
    have ha := product_size h
    obtain ⟨a,b,c,hb,_,ab,ac,bc⟩ := h
    have prim : PrimitiveSum A B C := ⟨a,b,c,ab,bc,ac,Or.inr (Or.inl hb)⟩
    have symm : logHt B A C = log B := by rw [logHt,max_left_comm]; exact ht
    have r := oriented hg prim (ht ▸ h30)
    have s := oriented hg prim.bac (symm ▸ h30)
    rw [ht] at r
    rw [symm] at s
    have both := add_le_add r s
    rw [joint prim,scoreTotal] at both
    have num : (15:ℝ)/2 * (1.64 + 2 * log 2 + 9/4 * log 3 + 7/30 * log 2) < 43 := by
      beal_num
    linarith only [ha,both,num]
  · linarith only [h30,logRad_nn (A*B),logExact_nn (A*B) 1,logExact_nn C 1,logExact_nn C 2]

public theorem refined_of_global (hg : Global Shape.Local) : RefinedGoal := by
  intro A B C h
  linarith only [sharpened_of_global hg A B C h]

public lemma charge_le_rad (N : ℕ) : logExact N 1 + logExact N 2 / 2 ≤ logRad N := by
  unfold logExact logRad
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have ht : 0 ≤ log p := log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
  split_ifs <;> first | omega | linarith

public theorem weighted_of_global (hg : Global Shape.Local) : WeightedGoal := by
  intro A B C h
  linarith only [refined_of_global hg A B C h,charge_le_rad C]

#print axioms sharpened_of_global
#print axioms weighted_of_global
end Weighted
