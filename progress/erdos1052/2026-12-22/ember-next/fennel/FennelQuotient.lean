import FennelCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fennel_quotient (H : NettleUpper e d f x j h q)
    (wx : w≤j-x) (wp : 1≤w) (quot : n=(q-1)/2^w)
    (eq : d ≡ a [MOD 2^w]) : q=n*2^w+a%2^w := by
  have oq := H.oq
  have lim := Nat.mod_lt (q-1) (show 0<2^w by positivity)
  have part := Nat.mod_add_div (q-1) (2^w)
  rw [←quot,mul_comm (2^w)] at part
  have low : (q-1)%2^w+1<2^w := by
    have dv := pow_dvd_pow 2 wp
    have dv' : 2∣(2^w) := dv
    have even := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dv' n)
    omega
  have sm : q%2^w=(q-1)%2^w+1 := by
    conv_lhs => rw [show q=(q-1)%2^w+1+n*2^w by omega]
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt low]
  have jm : 2^w∣2^j := pow_dvd_pow 2 (by omega)
  have left : d+2^(j-x)*f ≡ d [MOD 2^w] := by
    rw [add_comm]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 wx) _)
  have right : 2*2^j+q ≡ q [MOD 2^w] :=
    Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_right jm _)
  rw [H.ex] at left
  have same : q%2^w=a%2^w := right.symm.trans (left.trans eq)
  omega

#print axioms fennel_quotient

end FiveSeedForest
