import TuberoseSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem tuberose_log (growth : 33^b*s≤((13500000+18*(L-b))*2^23)*40^b)
    (excess : L-b≤16384*2^r) : 18*Nat.log 2 s≤840+5*b+18*r := by
  by_cases sp : 0<s
  · have k : 13500000+18*(L-b)≤13800000*2^r := by
      have := Nat.one_le_pow r 2 (by decide)
      omega
    have small : ((13500000+18*(L-b))*2^23)^18<2^(840+18*r+1) := by
      apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^23) k) 18).trans_lt
      rw [mul_right_comm 13800000,mul_pow,←pow_mul,show 840+18*r+1=841+r*18 by omega,pow_add]
      exact Nat.mul_lt_mul_of_pos_right (by decide +kernel : (13800000*2^23:ℕ)^18<2^841)
        (by positivity)
    have := quercus_weight (B:=840+18*r) growth sp small
    omega
  rw [Nat.eq_zero_of_not_pos sp,Nat.log_zero_right]
  omega

theorem tuberose_equal (bad : PoppyBad e d)
    (D : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (split : u=2*w+t) (op : Odd P) (ps : P.natAbs≤2^L)
    (size : δ.natAbs≤2^L) (md : P*q ≡ δ [ZMOD 2^w]) :
    18*Nat.log 2 (w/(g+t+1))≤840+5*L := by
  exact tuberose_log (r:=0) (tuberose_signed bad D le_rfl split op ps size md) (by omega)

#print axioms tuberose_log
#print axioms tuberose_equal

end FiveSeedForest
