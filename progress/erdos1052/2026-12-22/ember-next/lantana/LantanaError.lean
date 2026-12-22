import LantanaSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_error (xp : 0<X) (dhi : D<2*X) (cle : C≤X)
    (base : V*Y=2*X) (tiny : (2*q+1)*V<Z) : C+q*D<Y*Z := by
  have yp : 0<Y := by
    by_contra! no
    rw [show Y=0 by omega,mul_zero] at base
    omega
  have a : C+q*D≤(2*q+1)*X := by
    nlinarith only [cle,Nat.mul_le_mul_left q dhi.le]
  have b := Nat.mul_lt_mul_of_pos_left tiny yp
  rw [mul_left_comm Y, mul_comm Y V,base] at b
  exact a.trans_lt ((Nat.mul_le_mul_left (2*q+1) (show X≤2*X by omega)).trans_lt b)

theorem lantana_transfer (xp : 0<X) (ax : M*X^2=A*2^k)
    (mid : q*X^2=C*X^2+2^k*N^2) (endz : 4*2^k*Z=C*X) :
    A*q=M*(N^2+4*X*Z) := by
  apply mul_right_cancel₀ (show X^2≠0 by positivity)
  calc
    A*q*X^2 = A*(C*X^2+2^k*N^2) := by rw [mul_assoc,mid]
    _ = A*(C*X)*X+A*2^k*N^2 := by ring
    _ = A*(4*2^k*Z)*X+A*2^k*N^2 := by rw [endz]
    _ = A*2^k*(N^2+4*X*Z) := by ring
    _ = M*(N^2+4*X*Z)*X^2 := by rw [←ax];ring

#print axioms lantana_error
#print axioms lantana_transfer

end FiveSeedForest
