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
import all Height

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Weighted
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

open WeightedReview

/-- Simultaneous version. The second row uses the square roots i*y and i*x,
so the ratio is minus the first ratio. Both rows enter one call of Global. -/
theorem bothRows (hg : Global Shape.Local) {A B C : ℕ} (h : PrimitiveSum A B C)
    (ht : 30 ≤ logHt A B C) :
    scoreTotal (A*B) C / 2 ≤ logHt A B C / 3 + 2.34 := by
  classical
  obtain ⟨X,Y,hX,hY,hd⟩ := signed h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω,hω⟩ := hex.exists_root Qbar
  have ha := h.a_pos
  have hb := h.b_pos
  have hc := h.c_pos
  have ix : (i*x)^2 = ((-X:ℤ):Qbar) := by rw [mul_pow,hi,hx,Int.cast_neg,neg_one_mul]
  have iy : (i*y)^2 = ((-Y:ℤ):Qbar) := by rw [mul_pow,hi,hy,Int.cast_neg,neg_one_mul]
  have hnX : (-X).natAbs = A := by simpa using hX
  have hnY : (-Y).natAbs = B := by simpa using hY
  have hnd : -X - -Y = C := by omega
  obtain ⟨r,cr,mr,sr,er⟩ := envelope ω hx hy (by omega) (by omega) (by omega)
  obtain ⟨s,cs,ms,ss,es⟩ := envelope ω iy ix (by omega) (by omega) (by omega)
  let R := r ∪ s
  have st : inverseStable ω R := by
    intro z hz σ
    rcases Finset.mem_union.mp hz with hr|hs
    · have hz' := sr z hr σ
      exact ⟨fun h' => Finset.mem_union.mpr (.inl (hz'.1 h')),
        fun h' => Finset.mem_union.mpr (.inl (hz'.2 h'))⟩
    · have hz' := ss z hs σ
      exact ⟨fun h' => Finset.mem_union.mpr (.inr (hz'.1 h')),
        fun h' => Finset.mem_union.mpr (.inr (hz'.2 h'))⟩
  have avoid : ∀ z ∈ R, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (er z) (es z)
  let a (j : Bool) := if j then y+x else i*x+i*y
  let b (j : Bool) := if j then y-x else i*x-i*y
  have mem : ∀ j, a j/b j ∈ R := by
    intro j
    cases j
    · exact Finset.mem_union.mpr (.inr ms)
    · exact Finset.mem_union.mpr (.inl mr)
  let g (p : Nat.Primes) := (credit A B C p + credit B A C p)/2
  have sg : HasPrimeSum g (scoreTotal (A*B) C / 2) := by
    rw [← joint h]
    exact (HasPrimeSum.add ⟨fin A B C,rfl⟩ ⟨fin B A C,rfl⟩).div_const 2
  have hcap : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  have hh : primeSum g ≤ log 2 + logHt A B C / 3 + hex.delta +
      max 0 (log ((hex.n:ℝ)*R.card/2) + budget 3) := by
    apply hg hex ω R a b 3 _ g cap hω st avoid mem (by norm_num) sg.fin hcap.fin
    · intro j σ
      cases j <;> simp only [a,b,Bool.false_eq_true,ite_false,ite_true,map_add,map_sub]
      · rw [show logHt A B C = logHt B A C by rw [logHt,logHt,max_left_comm]]
        exact arch h.bac hnY hnX hnd (by rw [← map_pow,iy,map_intCast])
          (by rw [← map_pow,ix,map_intCast])
      · exact arch h hX hY hd (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
    · intro p σ
      let d (j : Bool) := (if j then credit A B C p else credit B A C p) -
        hex.padMin (σ (a j)) (σ (b j))
      refine ⟨d,?_,?_⟩
      · intro j
        cases j <;> simp only [d,a,b,Bool.false_eq_true,ite_false,ite_true,map_add,map_sub]
        · exact place h.bac hnY hnX hnd (by rw [← map_pow,iy,map_intCast])
            (by rw [← map_pow,ix,map_intCast])
        · exact place h hX hY hd (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
      · simp [d,g]; linarith
    · rw [hcap.eq]
      linarith [log_pos (by norm_num : (1:ℝ) < 2)]
  have hsize : R.card ≤ 4 := by
    have hu := Finset.card_union_le r s
    rw [cr,cs] at hu
    exact hu
  have hn : 0 < R.card := Finset.card_pos.mpr ⟨_,mem true⟩
  have h6 : log ((hex.n:ℝ)*R.card/2) ≤ log 6 := by
    rw [show (hex.n:ℝ) = 3 by norm_num [n]]
    apply log_le_log (by positivity)
    linarith [show (R.card:ℝ) ≤ 4 by exact_mod_cast hsize]
  have high := max_le_max (le_refl (0:ℝ)) (add_le_add_left h6 (budget 3))
  have overhead : log 2 + hex.delta + max 0 (log 6 + budget 3) ≤ 2.34 := by
    simp only [delta,e,budget]
    beal_num
  rw [sg.eq] at hh
  linarith only [hh,high,overhead]

public theorem paired_of_global (hg : Global Shape.Local) (A B C : ℕ) (h : Inputs A B C) :
    log B < 7/2 * logRad (A*B) + 2 * logExact (A*B) 1 +
      5 * logExact C 1 + 5/2 * logExact C 2 + 48 := by
  by_cases h30 : 30 ≤ log B
  · have hs := product_size h
    obtain ⟨a,b,c,hb,_,ab,ac,bc⟩ := h
    have prim : PrimitiveSum A B C := ⟨a,b,c,ab,bc,ac,Or.inr (Or.inl hb)⟩
    have ht : logHt A B C = log B := by unfold logHt; rw [show max A (max B C) = B by omega]
    have both := bothRows hg prim (ht ▸ h30)
    rw [ht,scoreTotal] at both
    have num : (15:ℝ)/2 * (2.34 + 2 * log 2 + 9/4 * log 3 + 7/30 * log 2) < 48 := by
      beal_num
    linarith only [hs,both,num]
  · linarith only [h30,logRad_nn (A*B),logExact_nn (A*B) 1,logExact_nn C 1,logExact_nn C 2]

#print axioms paired_of_global
end Weighted
