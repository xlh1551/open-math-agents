import MyrtlePair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem myrtle_combine (gap : r=p+g)
    (a : q+X ≡ 1+B+2*C*T [MOD p]) (b : T*q+X ≡ T*(1+B)+2*C [MOD r]) :
    g*T*q+X*r*T+2*C*p ≡ g*T*(1+B)+2*C*r*T^2+p*X [MOD p*r] := by
  have md := ((a.mul_right' r).mul_right T).add (b.symm.mul_left' p)
  apply Nat.ModEq.add_left_cancel' (p*T*(q+1+B))
  rw [gap] at md ⊢
  convert md using 1 <;> ring

#print axioms myrtle_combine

end FiveSeedForest
