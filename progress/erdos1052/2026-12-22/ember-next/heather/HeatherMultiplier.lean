import HeatherSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem heather_k (ep : 0<e) (gap : Nat.log 2 e≤u) (lo : 2^u<2*(e*k))
    (hi : e*k<2*2^u) : 2^(u-Nat.log 2 e)<4*k ∧ k<2^(u-Nat.log 2 e+1) := by
  let s := Nat.log 2 e
  have low := Nat.pow_log_le_self 2 ep.ne'
  have high := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  rw [pow_succ] at high
  have base : 2^s*2^(u-s)=2^u := by rw [←pow_add,Nat.add_sub_of_le gap]
  have pos : 0<2^s := by positivity
  have lk : 2^s*k≤e*k := Nat.mul_le_mul_right k low
  have hk : e*k≤2^s*2*k := Nat.mul_le_mul_right k high.le
  change 2^(u-s)<4*k ∧ k<2^(u-s+1)
  constructor
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [base]
    exact lo.trans_le (by nlinarith only [hk])
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [pow_succ,←mul_assoc,base,mul_comm _ 2]
  exact lk.trans_lt hi

theorem heather_mod (time : u=2*v+1) (wu : w≤u) (wv : w≤v+2)
    (eq : (q:ℤ)+e*k=1+2*(2^v-r)^2) :
    q+e*k ≡ 1+2*r.natAbs^2 [MOD 2^w] := by
  have first : 2^u ≡ 0 [MOD 2^w] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 wu)
  have aux : (2:ℤ)^(v+2) ≡ 0 [ZMOD ((2:ℕ)^w:ℤ)] := by
    have := Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 wv))
    push_cast at this ⊢
    exact this
  have id : (q:ℤ)+e*k+2^(v+2)*r=1+2*r^2+2^u := by
    rw [eq,time,pow_add (2:ℤ) v 2,pow_succ (2:ℤ) (2*v),mul_comm 2 v,pow_mul]
    ring
  apply Int.natCast_modEq_iff.mp
  have a := (aux.mul_right r).add_left ((q:ℤ)+e*k)
  have b := (Int.natCast_modEq_iff.mpr first).add_left (1+2*r^2)
  rw [id,zero_mul,add_zero] at a
  push_cast at b ⊢
  rw [sq_abs]
  rw [add_zero] at b
  exact a.symm.trans b

#print axioms heather_k
#print axioms heather_mod

end FiveSeedForest
