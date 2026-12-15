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

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Weighted
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A B C : ℕ}

lemma roots (hX : X.natAbs = A) (ha : 0 < A) (hx : x^2 = X) :
    JExact x ((A.factorization p.val : ℝ)/2) ((A.factorization p.val : ℝ)/2 - 1 - w p) ∧
    (A.factorization p.val = 0 → JExact x 0 (-w p)) := by
  have j := int_exact p hX ha
  rw [← hx] at j
  refine ⟨by simpa only [Nat.cast_ofNat] using j.of_pow (two p), ?_⟩
  intro hu
  rw [hu,Nat.cast_zero] at j
  have ju : JExact (x^2) 0 (0-0) := by
    rw [hx] at j ⊢
    exact ((JBound.intCast X).exact j.val).mono (by norm_num)
  simpa using ju.of_pow (two p)

lemma nearQuotient {v : PadicAlgCl p.val} {j : ℝ}
    (jet : JExact x (j/2) (j/2 - 1 - w p))
    (unit : JExact v 0 (-(1+w p))) :
    JBound (2*x/v) (j/2) (j/2-1) := by
  have twoJ := JExact.two_of (show VExact p.val (2:PadicAlgCl p.val) (w p) from VExact.two)
  apply ((twoJ.mul jet).div unit).bound.mono (by linarith [w_bounds p])
  simp only [neg_zero,zero_add]
  exact le_min (by linarith [w_bounds p]) (le_min (by linarith [w_bounds p]) (by linarith [w_bounds p]))

def credit (A B C : ℕ) (p : Nat.Primes) : ℝ :=
  earn true (A.factorization p.val) + earn false (B.factorization p.val) -
    charge (C.factorization p.val) - fee p

theorem place (h : PrimitiveSum A B C) (hX : X.natAbs = A) (hY : Y.natAbs = B)
    (hd : Y-X = C) (hx : x^2 = X) (hy : y^2 = Y) :
    Pays p (y+x) (y-x) (credit A B C p) := by
  have disjoint {a b : ℕ} (c : Nat.Coprime a b) (hdvd : p.val ∣ a) : b.factorization p.val = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun h' => p.property.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd hdvd h')
  obtain ⟨ja,ua⟩ := roots (p:=p) hX h.a_pos hx
  obtain ⟨jb,ub⟩ := roots (p:=p) hY h.b_pos hy
  have jc := int_exact p (X:=Y-X) (A:=C) (by omega) h.c_pos
  rw [Int.cast_sub,← hy,← hx] at jc
  unfold credit
  by_cases pc : p.val ∣ C
  · have za := disjoint h.ac.symm pc
    have zb := disjoint h.bc.symm pc
    rw [za,zb,show earn true 0 = 0 from rfl,show earn false 0 = 0 from rfl,add_zero,zero_sub]
    exact gap (p.property.factorization_pos_of_dvd h.c_pos.ne' pc) jc (ua za) (ub zb)
  have zc := Nat.factorization_eq_zero_of_not_dvd pc
  rw [zc,show charge 0 = 0 by norm_num [charge], sub_zero]
  rw [zc,Nat.cast_zero,sq_sub_sq] at jc
  have ax : JBound x 0 (-(1+w p)) := ja.bound.mono (by positivity)
    (by linarith [show (0:ℝ) ≤ A.factorization p.val by positivity])
  have by' : JBound y 0 (-(1+w p)) := jb.bound.mono (by positivity)
    (by linarith [show (0:ℝ) ≤ B.factorization p.val by positivity])
  obtain ⟨ru,rv⟩ := unit_factors jc.val (by'.add ax).val (by'.sub ax).val
  have hu := (by'.add ax).exact ru
  have hv := (by'.sub ax).exact rv
  have idle : JExact ((y+x)/(y-x)) 0 (0 - (1+w p)) := by
    simpa using hu.div hv
  rw [Pays,padMin,ru.padVal,rv.padVal,min_self,mul_zero,sub_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_bounds p).1⟩
  by_cases pa : p.val ∣ A
  · rw [disjoint h.ab pa,show earn false 0 = 0 from rfl,add_zero]
    apply nearFlag true (p.property.factorization_pos_of_dvd h.a_pos.ne' pa) _ idle
    change JBound ((y+x)/(y-x)-1) _ _
    rw [show (y+x)/(y-x)-1 = 2*x/(y-x) by field_simp [rv.ne]; ring]
    exact nearQuotient ja hv
  have za := Nat.factorization_eq_zero_of_not_dvd pa
  rw [za,show earn true 0 = 0 from rfl,zero_add]
  by_cases pb : p.val ∣ B
  · apply nearFlag false (p.property.factorization_pos_of_dvd h.b_pos.ne' pb) _ idle
    change JBound ((y+x)/(y-x)- -1) _ _
    rw [show (y+x)/(y-x)- -1 = 2*y/(y-x) by field_simp [rv.ne]; ring]
    exact nearQuotient jb hv
  have zb := Nat.factorization_eq_zero_of_not_dvd pb
  rw [zb,show earn false 0 = 0 from rfl]
  have hq : JExact ((y+x)/(y-x)) 0 (0 - w p) := by
    simpa using (((ub zb).bound.add (ua za).bound).exact ru).div
      (((ub zb).bound.sub (ua za).bound).exact rv)
  apply Local.inactive hq (w_bounds p).1
  rw [wild_hex, abs_zero, zero_div]
  exact le_min (by linarith [reserve p,w_bounds p]) (by linarith [reserve p,w_bounds p])

end Weighted
