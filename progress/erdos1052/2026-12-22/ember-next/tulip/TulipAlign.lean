import TulipResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_align (xp : 0<x) (az : A=1+x*z) (db : d=A+x^3*B)
    (rq : q=R+x^3*t) (ar : A*R=(A-1)^3+1)
    (dv : x^3*(2*x)∣d*q-1) : 2*x∣B*q+t+z^3+x*z*t := by
  have val : A*q=1+x^3*(t+z^3+x*z*t) := by
    rw [rq,mul_add,ar,az,Nat.add_sub_cancel_left]
    ring
  have id : d*q=1+x^3*(B*q+t+z^3+x*z*t) := by
    rw [db,add_mul,val]
    ring
  rw [id,Nat.add_sub_cancel_left] at dv
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<x^3) dv

theorem tulip_first (H : Sweetpea e d j h u g m q) (cut : 4*l+1≤u) :
    (2^l)^3*(2*2^l)∣d*q-1 := by
  rw [←H.lower.first,Nat.add_sub_cancel,←pow_mul,mul_comm 2 (2^l),←pow_succ,
    ←pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _

#print axioms tulip_align
#print axioms tulip_first

end FiveSeedForest
