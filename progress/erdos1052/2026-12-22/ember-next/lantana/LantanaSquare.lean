import LantanaParent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_square (mp : 0<M)
    (zle : Z≤Y) (yle : Y≤X) (base : N+Y=2*X)
    (err : C+q*D<Y*Z)
    (eq : M*D^2+(C+q*D)=M*(N^2+4*X*Z)) (cp : 0<C) :
    N+Z<D ∧ D<N+2*Z := by
  have first : (N+Z)^2+Y*Z≤N^2+4*X*Z := by
    nlinarith only [congrArg (· * Z) base,Nat.mul_le_mul_right Z zle]
  have second : N^2+4*X*Z≤(N+2*Z)^2 := by
    nlinarith only [congrArg (· * Z) base,Nat.zero_le (Z^2),
      Nat.mul_le_mul_right Z (show X≤N by omega)]
  constructor
  · by_contra! le
    have a := Nat.mul_le_mul_left M ((Nat.add_le_add_right (Nat.pow_le_pow_left le 2) (Y*Z)).trans first)
    rw [mul_add M (D^2)] at a
    have b := Nat.mul_le_mul_right (Y*Z) mp
    omega
  by_contra! le
  have a := Nat.mul_le_mul_left M (second.trans (Nat.pow_le_pow_left le 2))
  omega

#print axioms lantana_square

end FiveSeedForest
