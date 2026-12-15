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

/-!
Weighted estimates at q = 3. The private helpers from OpenAI's
DegreeSixBound are accessed with 'import all'. The orientation strategy
also occurs in F. Tariolle's q = 4 consecutive-factor proof.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Weighted
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

def slope (s : Bool) : ℝ := if s then 2/3 else 4/15
def earn (s : Bool) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then -1/2 else slope s * ((j:ℝ)/2-1)
def charge (m : ℕ) : ℝ :=
  if m = 1 then 2/3 else if m = 2 then 1/3 else 0
def fee (p : Nat.Primes) : ℝ :=
  2 * (if p.val = 2 then 1 else 0) + 9/4 * (if p.val = 3 then 1 else 0)

theorem rating (s : Bool) : slope s ≤ score 3 (hex.weightLog s) 1 1 := by
  cases s <;> simp only [slope, score, weightLog, Bool.false_eq_true, ite_false, ite_true] <;> beal_num

theorem pair (j : ℕ) :
    earn true j + earn false j =
    7/15 * (j:ℝ) - 14/15 * (if j = 0 then 0 else 1) - 8/15 * (if j = 1 then 1 else 0) := by
  by_cases a : j = 0
  · subst j; norm_num [earn]
  by_cases b : j = 1
  · subst j; norm_num [earn]
  simp [earn,a,b,slope]
  ring

theorem fee_nn (p : Nat.Primes) : 0 ≤ fee p := by
  unfold fee; split_ifs <;> norm_num

variable {p : Nat.Primes} {z : PadicAlgCl p.val}

theorem nearFlag (s : Bool) {j : ℕ} (hj : 0 < j)
    (h : JBound (z - ε s) ((j:ℝ)/2) ((j:ℝ)/2-1))
    (idle : JExact z 0 (0 - (1 + w p))) :
    hex.Local p 3 z (earn s j - fee p) := by
  by_cases hp : p.val = 3
  · have e : w p = 0 := by norm_num [w,hp]
    by_cases h5 : 5 ≤ j
    · have j5 : (5:ℝ) ≤ j := by exact_mod_cast h5
      refine Local.scaled s ((j:ℝ)/2 - 5/2) 1 (slope s) h ?_ (by linarith)
        (by norm_num) le_rfl ?_ ?_ (rating s) ?_
      · norm_num [vd,wild,n,hp]; linarith
      · cases s <;> norm_num [depth,vf,vd,wild,n,hp] <;> linarith
      · cases s <;> norm_num [depth,vf,vd,wild,n,hp] <;> linarith
      · have hn : j ≠ 1 := by omega
        cases s <;> norm_num [earn,hj.ne',hn,slope,fee,vf,vd,wild,n,hp] <;> linarith
    · apply Local.inactive idle (by rw [e]; norm_num)
      have j4 : (j:ℝ) ≤ 4 := by exact_mod_cast (show j ≤ 4 by omega)
      cases s <;> norm_num [earn,hj.ne',slope,fee,vd,wild,n,hp,e] <;>
        split_ifs <;> norm_num <;> linarith
  · apply Local.mono (g := earn s j) _ (sub_le_self _ (fee_nn p))
    by_cases h1 : j = 1
    · refine .light s h ?_ ?_
      · norm_num [vd,wild,n,hp,h1]
      · cases s <;> norm_num [earn,h1,depth,vd,vf,wild,n,hp]
    have j2 : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    refine Local.scaled s ((j:ℝ)/2 - 1) 1 (slope s) h ?_ (by linarith)
      (by norm_num) le_rfl ?_ ?_ (rating s) ?_
    · norm_num [vd,wild,n,hp]; linarith
    · cases s <;> norm_num [depth,vf,vd,wild,n,hp]
    · cases s <;> norm_num [depth,vf,vd,wild,n,hp]
    · cases s <;> norm_num [earn,hj.ne',h1,slope,vf,vd,wild,n,hp] <;> linarith

end Weighted
