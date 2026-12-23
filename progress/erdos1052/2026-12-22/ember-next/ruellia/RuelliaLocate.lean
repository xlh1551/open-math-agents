import RuelliaValue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem rll_dyadic (pos : 0<Y) (small : Y<2^b) :
    ∃ n s : ℕ, n+s=b ∧ 1≤s ∧ 2^n≤Y ∧ Y<2*2^n ∧
    2^b≤2^s*Y ∧ 2^s*(Y+1)≤2*2^b := by
  let n := Nat.log 2 Y
  have low : 2^n≤Y := Nat.pow_log_le_self 2 pos.ne'
  have upper : Y<2*2^n := by
    rw [←pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide : 1<2) Y
  have less : n<b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (low.trans_lt small)
  have wp : 2^b=2^(b-n)*2^n := by rw [←pow_add,Nat.sub_add_cancel less.le]
  refine ⟨n,b-n,by omega,by omega,low,upper,?_,?_⟩
  · rw [wp];exact Nat.mul_le_mul_left _ low
  rw [wp,mul_left_comm 2]
  exact Nat.mul_le_mul_left _ upper

theorem rll_select (eq : c+1+Y=F*(z*B)) (low : F≤Y) (high : Y<2*F)
    (block : F*C≤c ∧ c<F*(C+1)) : C+2=z*B := by
  have lhs : F*(C+1)<F*(z*B) := by rw [mul_add,mul_one];omega
  have rhs : F*(z*B)<F*(C+3) := by
    rw [mul_add,mul_one] at block
    rw [mul_add F C]
    omega
  have l := Nat.lt_of_mul_lt_mul_left lhs
  have r := Nat.lt_of_mul_lt_mul_left rhs
  omega

theorem rll_phase_bit (sp : 1≤s) (eq : C+2=2^s*B)
    (md : B%15=2 ∨ B%15=4) (good : endiveDigit (C%15)=true) :
    4≤2^s ∧ (2^s%15=1 ∨ 2^s%15=8) := by
  have cmp := congrArg (·%15) eq
  rw [Nat.mul_mod] at cmp
  have ph := rll_pow s
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at good
  have res : 2^s%15=1 ∨ 2^s%15=8 := by
    rcases md with h|h <;> rw [h] at cmp <;> omega
  exact ⟨Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤s),res⟩

theorem rll_pick (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (len : k+b=m)
    (gap : pavC d m+1+Y=2^b*B) (pos : 0<Y) (small : Y<2^b)
    (md : B%15=2 ∨ B%15=4) (start : 2≤k) :
    ∃ s : ℕ, s≤m+3 ∧ 4≤2^s ∧ (2^s%15=1 ∨ 2^s%15=8) ∧
    2^b≤2^s*Y ∧ 2^s*(Y+1)≤2*2^b := by
  obtain ⟨n,s,add,sp,lo,hi,l,h⟩ := rll_dyadic pos small
  have endpt : k+s+n=m := by omega
  have block := qis_block bad H endpt.le
  rw [endpt] at block
  rw [←add,pow_add,mul_assoc] at gap
  have eq := rll_select gap lo hi block
  have bit := rll_phase_bit sp eq md (pav_digit bad H (by omega) (by omega))
  exact ⟨s,by omega,bit.1,bit.2,l,h⟩

#print axioms rll_dyadic
#print axioms rll_select
#print axioms rll_phase_bit
#print axioms rll_pick

end FiveSeedForest
