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

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Weighted
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

variable {p : Nat.Primes} {u v x y : PadicAlgCl p.val} {m : ℕ}

/-- The normalization of a local contribution in the cyclic comparison. -/
def Pays (p : Nat.Primes) (u v : PadicAlgCl p.val) (b : ℝ) : Prop :=
  hex.Local p 3 (u/v) (b - hex.padMin u v) ∧ hex.padMin u v ≤ cap p

lemma charge_floor (m : ℕ) (hm : 0 < m) : 1 - (m:ℝ)/3 ≤ charge m ∧ 0 ≤ charge m := by
  by_cases h1 : m = 1
  · subst m; norm_num [charge]
  by_cases h2 : m = 2
  · subst m; norm_num [charge]
  have : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  simp [charge,h1,h2]
  linarith

lemma reserve (p : Nat.Primes) : hex.vd p.val + 2*w p ≤ fee p := by
  by_cases a : p.val = 2 <;> by_cases b : p.val = 3 <;> norm_num [vd,wild,n,w,fee,a,b]

lemma gap_peeled {α β : ℝ} (hm : 0 < m)
    (hu : JExact u α (α-1)) (hv : JExact v β (β-1))
    (hs : α+β = m) (h0 : 0 ≤ min α β) (h2 : min α β ≤ w p) :
    Pays p u v (- charge m - fee p) := by
  have h₁ : (m:ℝ) - 2*w p ≤ |α-β| := by
    rcases le_total α β with h|h
    · rw [min_eq_left h] at h2
      linarith [neg_le_abs (α-β)]
    · rw [min_eq_right h] at h2
      linarith [le_abs_self (α-β)]
  rw [Pays, padMin, hu.padVal, hv.padVal, cap, show (hex.n:ℝ) = 3 by norm_num [n]]
  refine ⟨.inactive (hu.div_loss hv) (by norm_num) ?_, by gcongr⟩
  rw [wild_hex, show (hex.n:ℝ) = 3 by norm_num [n]]
  have hh := charge_floor m hm
  exact le_min (by linarith [reserve p, (w_bounds p).1])
    (by linarith [reserve p, (w_bounds p).1])

/-- The sole ramified low-multiplicity case where peeling does not apply. -/
lemma gap_two_once (hp : p.val = 2) (hu : JBound u 0 (-w p)) (hv : JBound v 0 (-w p))
    (h : VExact p.val (u*v) 1) : Pays p u v (- charge 1 - fee p) := by
  obtain ⟨uh,vh⟩ := mul_ne_zero_iff.mp h.ne
  obtain ⟨α, ha⟩ := VExact.exists (p:=p.val) uh
  obtain ⟨β, hb⟩ := VExact.exists (p:=p.val) vh
  have hs := (ha.mul hb).unique h
  have a := ha.bound_iff.mp hu.val
  have b := hb.bound_iff.mp hv.val
  have e : w p = 1 := by simp [w,hp]
  have hu' := (hu.exact ha).mono (e := α - 2) (by linarith)
  have hv' := (hv.exact hb).mono (e := β - 2) (by linarith)
  rw [Pays,padMin,ha.padVal,hb.padVal,cap,e,show (hex.n:ℝ) = 3 by norm_num [n]]
  have t := le_min a b
  refine ⟨.inactive (hu'.div_loss hv') (by norm_num) ?_, ?_⟩
  · norm_num [charge,fee,vd,wild,n,hp]
    constructor <;> linarith [abs_nonneg (α-β)]
  · linarith [min_le_left α β]

theorem gap (hm : 0 < m) (hc : JExact (y^2-x^2) (m:ℝ) ((m:ℝ)-1))
    (hx : JExact x 0 (-w p)) (hy : JExact y 0 (-w p)) :
    Pays p (y+x) (y-x) (-charge m - fee p) := by
  by_cases special : p.val = 2 ∧ m = 1
  · obtain ⟨hp,rfl⟩ := special
    apply gap_two_once hp (hy.bound.add hx.bound) (hy.bound.sub hx.bound)
    rw [← sq_sub_sq]
    simpa using hc.val
  have depth : w p < m ∧ w p ≤ (m:ℝ) - w p := by
    by_cases h2 : p.val = 2
    · have : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      simp only [w,h2,ite_true]; constructor <;> linarith
    · have : (0:ℝ) < m := by exact_mod_cast hm
      simp only [w,h2,ite_false]; constructor <;> linarith
  have hp2 : VExact p.val (2 : PadicAlgCl p.val) (w p) := VExact.two
  have h1 := hx.mono (e := 0-1) (by linarith [w_bounds p])
  rcases hc.peel_sq h1 hp2 depth.1 depth.2 with ⟨hv,hu⟩ | ⟨hu,hv⟩ <;>
    refine gap_peeled hm hu hv (by ring) (le_min ?_ ?_) ?_ <;>
    first | exact min_le_left .. | exact min_le_right .. | linarith [w_bounds p]

end Weighted
