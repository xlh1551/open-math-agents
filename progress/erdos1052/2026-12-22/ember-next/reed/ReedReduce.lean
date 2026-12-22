import ReedSplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem reed_lift (sq : R^2=B*T) (base : 2*R*a+B ≡ q*a+3*q*R [MOD T+1]) :
    (4*B+q^2)*a+3*q^2*R ≡ 2*B*R+7*B*q [MOD T+1] := by
  have h := (base.mul_right (2*R+q)).add_right (4*B*a+6*q*B)
  have step : (T+1)*(4*B*a)+(2*q*R*a+(2*B*R+7*B*q)) ≡
      (T+1)*(6*q*B)+(2*q*R*a+((4*B+q^2)*a+3*q^2*R)) [MOD T+1] := by
    have l : (T+1)*(4*B*a)+(2*q*R*a+(2*B*R+7*B*q)) =
        (2*R*a+B)*(2*R+q)+(4*B*a+6*q*B) := by
      nlinarith only [congrArg (· * (4*a)) sq]
    have r : (T+1)*(6*q*B)+(2*q*R*a+((4*B+q^2)*a+3*q^2*R)) =
        (q*a+3*q*R)*(2*R+q)+(4*B*a+6*q*B) := by
      nlinarith only [congrArg (· * (6*q)) sq]
    rwa [l,r]
  rw [Nat.modulus_mul_add_modEq_iff,Nat.modEq_modulus_mul_add_iff] at step
  exact (Nat.ModEq.add_left_cancel' _ step).symm

#print axioms reed_lift

end FiveSeedForest
