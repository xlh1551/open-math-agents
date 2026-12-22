import HibiscusSlow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_early (low : 7≤D) (qp : 0<q)
    (eq : B*D^2+(q*D+1)=2^j*q) (disc : q^2≤4*B) (ju : 2^j∣B) : False := by
  have dv : 2^j∣q*D+1 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left ju (D^2))).mp
    rw [eq]
    exact dvd_mul_right _ _
  have fit := Nat.le_of_dvd (Nat.succ_pos _) dv
  have small : D^2*q<4*2^j := by
    apply lt_of_mul_lt_mul_right _ qp.le
    nlinarith only [Nat.mul_le_mul_left (D^2) disc,eq,Nat.zero_le (q*D)]
  nlinarith only [small,fit,Nat.mul_le_mul_left (D*q) low,
    Nat.mul_le_mul_right q low,qp]

#print axioms hibiscus_early

end FiveSeedForest
