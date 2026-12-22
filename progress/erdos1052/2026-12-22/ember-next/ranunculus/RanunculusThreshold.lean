import QuercusBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def Ranunculus (A s : ℕ) : Prop :=
  2^44*(12*A)^7≤s^4 ∨ 16888+295*(Nat.log 2 (12*A)+1)<324*Nat.log 2 s

theorem ranunculus_high (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) h u g m q k)
    (odd : A%2=1) (ap : 1<A) (cp : 0<c) (res : A*e ≡ c [MOD 2^(Nat.log 2 e)])
    (large : Ranunculus A (Nat.log 2 e)) : 5*A≤c*k := by
  by_contra! low
  have kp : 0<k := by
    by_contra! no
    have ek := H.ek
    rw [show k=0 by omega,mul_zero] at ek
    omega
  have ks := Nat.le_mul_of_pos_left k cp
  have md := Int.natCast_modEq_iff.mpr res
  push_cast at md
  have qr : 4*(3*(A:ℤ)-(c:ℤ)*k).natAbs<12*A := by
    rw [←Int.natCast_mul]
    omega
  rcases large with a|b
  · exact a.not_gt (quercus_polynomial bad H odd md (by omega) (by omega) (by omega) qr)
  exact b.not_ge (quercus_rate bad H odd md (by omega) (by omega) (by omega) qr)

theorem ranunculus_easy (ap : 0<A)
    (large : 18363+295*Nat.log 2 A<324*Nat.log 2 s) : Ranunculus A s := by
  right
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) A
  have le : 12*A<2^(Nat.log 2 A+1+4) := by rw [pow_add _ _ 4];omega
  have := Nat.log_lt_of_lt_pow (show 12*A≠0 by omega) le
  omega

#print axioms ranunculus_high
#print axioms ranunculus_easy

end FiveSeedForest
