import ZamiaSieve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zamia_growth (low : 16≤r) : 225*(r+1)^2 ≤ 2^r := by
  induction r,low using Nat.le_induction with
  | base => decide
  | succ r low ih =>
    rw [pow_succ (2:ℕ) r]
    have le : (r+1+1)^2 ≤ 2*(r+1)^2 := by nlinarith
    omega

theorem zamia_cutoff (high : 80≤t) (eq : r=t/5) :
    225≤2^r ∧ 4*t≤21*r ∧ t*(9*(2^r)^4*t) ≤ 2^t := by
  have low : 16 ≤ r := by omega
  have big : 225 ≤ 2^r :=
    (show 225 ≤ 2^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨big,by omega,?_⟩
  have le : 9*t^2 ≤ 2^r := by
    calc
      _ ≤ 9*(5*(r+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 225*(r+1)^2 := by ring
      _ ≤ _ := zamia_growth low
  calc
    _ = 9*t^2*(2^r)^4 := by ring
    _ ≤ 2^r*(2^r)^4 := Nat.mul_le_mul_right _ le
    _ = 2^(r+r*4) := by rw [pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem zamia_propagate (pos : 0<t) (base : M*t ≤ 2^t) (le : t≤s) : M*s ≤ 2^s := by
  induction s,le using Nat.le_induction with
  | base => exact base
  | succ s le ih =>
    rw [pow_succ,mul_add,mul_one]
    have := Nat.le_mul_of_pos_right M (pos.trans_le le)
    omega

theorem zamia_small (bad : PoppyBad e d) (gt : 1<p) (dv : p∣e)
    (high : 80≤t) (eq : r=t/5) (le : p≤2^r) :
    e < 9*(2^r)^4*t := by
  obtain ⟨big,_,cap⟩ := zamia_cutoff high eq
  have bound := parsley_factor bad gt dv big le
  have low : 0 < e := by have := (quill_facts bad).2.2.1; omega
  have win : e < 9*(2^r)^4*Nat.log 2 e :=
    bound.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rcases le_total (Nat.log 2 e) t with st|ts
  · exact win.trans_le (Nat.mul_le_mul_left _ st)
  have small := (Nat.le_mul_of_pos_left _ (by omega : 0<t)).trans cap
  exact (win.not_ge ((zamia_propagate (by omega) small ts).trans
    (Nat.pow_log_le_self 2 low.ne'))).elim

#print axioms zamia_growth
#print axioms zamia_cutoff
#print axioms zamia_propagate
#print axioms zamia_small

end FiveSeedForest
