import AsterSieve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aster_growth (low : 28≤r) : 9*(9*r+8)^3 ≤ 2^r := by
  induction r,low using Nat.le_induction with
  | base => decide
  | succ r low ih =>
    have le : 4*(9*(r+1)+8) ≤ 5*(9*r+8) := by omega
    have cmp := Nat.pow_le_pow_left le 3
    rw [mul_pow,mul_pow] at cmp
    rw [pow_succ (2:ℕ) r]
    omega

theorem aster_cutoff (high : 252≤t) (eq : r=t/9) (xe : X=(2^r)^2) (low : 2^t≤N) :
    225≤X ∧ t^2≤90*r^2 ∧ t^2*(9*X^4*t) ≤ N ∧ 45*(N/48+1+X^4) ≤ N := by
  have big : 28≤r := by omega
  have size : 225≤X := by
    rw [xe]
    exact (show 225≤(2^4)^2 by decide).trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 2)
  have sq : t^2 ≤ 90*r^2 := by
    have := Nat.pow_le_pow_left (show 3*t ≤ 28*r by omega) 2
    rw [mul_pow,mul_pow] at this
    omega
  have aux : 2^r*X^4 ≤ N := by
    rw [xe,←pow_mul,←pow_mul,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show r+r*(2*4) ≤ t by omega)).trans low
  have prod : 2048*X^4 ≤ N :=
    (Nat.mul_le_mul_right _ (show 2048 ≤ 2^r from Nat.pow_le_pow_right
      (by decide : 0<2) (by omega : 11≤r))).trans aux
  refine ⟨size,sq,?_,?_⟩
  · calc
      _ = 9*t^3*X^4 := by ring
      _ ≤ 9*(9*r+8)^3*X^4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      _ ≤ _ := (Nat.mul_le_mul_right _ (aster_growth big)).trans aux
  · have := Nat.le_self_pow (by decide : 4≠0) X
    omega

theorem aster_rough (bad : PoppyBad e d) (big : 225≤X)
    (high : 252≤t) (cap : t^2*(9*X^4*t) ≤ 2^t) (lo : 9*X^4*t≤e)
    (pp : p.Prime) (le : p≤X) : ¬p∣e := by
  intro dv
  have bound := parsley_factor bad pp.one_lt dv big le
  have low : 0 < e := by have := (quill_facts bad).2.2.1; omega
  have win : e < 9*X^4*Nat.log 2 e :=
    bound.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rcases le_total (Nat.log 2 e) t with st|ts
  · exact lo.not_gt (win.trans_le (Nat.mul_le_mul_left _ st))
  have sp : 0<t := by omega
  have small := (Nat.le_mul_of_pos_left _ (by positivity : 0<t^2)).trans cap
  exact win.not_ge ((zamia_propagate sp small ts).trans (Nat.pow_log_le_self 2 low.ne'))

#print axioms aster_growth
#print axioms aster_cutoff
#print axioms aster_rough

end FiveSeedForest
