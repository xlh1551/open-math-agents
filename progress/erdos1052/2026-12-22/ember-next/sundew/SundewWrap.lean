import SundewLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sundew_envelope (st : s=w/(g+t+1)) (time : a≤w+t) (tb : t≤x+g+2) :
    a≤(s+2)*(2*g+3)*(x+1) := by
  have cut : w<(s+1)*(g+t+1) := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<g+t+1)).mp
    omega
  have cap : g+t+1≤(2*g+3)*(x+1) := by nlinarith
  apply (show a≤(s+2)*(g+t+1) by nlinarith only [cut,time,Nat.zero_le g]).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ cap

theorem sundew_wrap (ap : 2≤a) (st : s=w/(g+t+1)) (time : a≤w+t) (tb : t≤x+g+2)
    (cost : L+B+4-a+5≤x+8)
    (rate : 324*Nat.log 2 s≤16888+295*(L+B+4-a+5)) :
    Nat.log 2 a≤x+Nat.log 2 (2*g+3)+65 := by
  have prod := sundew_product ap (sundew_envelope st time tb)
  have log := sundew_log x
  omega

#print axioms sundew_envelope
#print axioms sundew_wrap

end FiveSeedForest
