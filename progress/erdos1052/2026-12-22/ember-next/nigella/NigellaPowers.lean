import MuscariData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ}

theorem ng_binom (Q i : ℕ) : (Q+i)*Q^i≤Q*(Q+1)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (Q+1) ih,Nat.zero_le (i*Q^i)]

theorem ng_double (qp : 0<Q) : 2*Q^Q≤(Q+1)^Q := by
  apply Nat.le_of_mul_le_mul_left _ qp
  nlinarith only [ng_binom Q Q]

theorem ng_fraction (unit : 2^a*Q^b≤P^b) (bp : 0<b) (n : ℕ) :
    2^(a*n/b)*Q^n≤P^n := by
  apply (Nat.pow_le_pow_iff_left bp.ne').mp
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]
  calc
    _ ≤ 2^(a*n)*Q^(n*b) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0<2) (Nat.div_mul_le_self _ _))
    _ = (2^a*Q^b)^n := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm n b]
    _ ≤ (P^b)^n := Nat.pow_le_pow_left unit _
    _ = _ := by rw [←pow_mul,mul_comm b n]

theorem ng_ratio (qp : 0<Q) (n : ℕ) : 2^(n/Q)*Q^n≤(Q+1)^n := by
  have h := ng_fraction (P:=Q+1) (Q:=Q) (a:=1) (b:=Q) (by simpa using ng_double qp) qp n
  simpa using h

#print axioms ng_binom
#print axioms ng_double
#print axioms ng_fraction
#print axioms ng_ratio

end FiveSeedForest
