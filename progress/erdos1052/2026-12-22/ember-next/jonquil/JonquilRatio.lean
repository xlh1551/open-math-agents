import JonquilScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jon_ratio (lo : X≤D) (hi : D<2*X) (prod : Z*V=4*B)
    (low : 3*V+4<4*T^2) (high : T^2<V)
    (below : B*D^2<(B+T^2)*X^2) (above : (B+T^2)*X^2<B*D^2+X^2) :
    X<Z*(D-X) ∧ Z*(D-X)<2*X := by
  obtain ⟨Y,hy⟩ := Nat.exists_eq_add_of_le lo
  rw [hy,Nat.add_sub_cancel_left]
  rw [hy] at below above hi
  have xp : 0<X := by omega
  have vp : 0<V := by omega
  constructor
  · by_contra! no
    have lim := Nat.mul_le_mul_left (V*X) no
    have err := Nat.mul_le_mul_left (B*Y) (show Y≤X by omega)
    have l := Nat.mul_lt_mul_of_pos_right low (by positivity : 0<X^2)
    have eq := congrArg (· * (X*Y)) prod
    nlinarith only [above,lim,err,l,eq]
  by_contra! no
  have lim := Nat.mul_le_mul_left (V*X) no
  have r := Nat.mul_lt_mul_of_pos_right high (by positivity : 0<X^2)
  have eq := congrArg (· * (X*Y)) prod
  nlinarith only [below,lim,r,eq,Nat.zero_le (B*Y^2)]

#print axioms jon_ratio

end FiveSeedForest
