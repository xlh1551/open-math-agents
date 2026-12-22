import WoodruffSide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem woodruff_scale (sq : R^2=B*T)
    (eq : x^2+4*B=4*q*R*T^n+q^2) :
    (M*R)^2=M^2*B*T ∧ (M*x)^2+4*(M^2*B)=4*(M*q)*(M*R)*T^n+(M*q)^2 := by
  constructor
  · rw [mul_pow,sq,mul_assoc]
  calc
    _ = M^2*(x^2+4*B) := by ring
    _ = _ := by rw [eq];ring

theorem woodruff_size (cap : M≤2^l) (bw : B≤2^w) (qw : q≤2^w) :
    M^2*B≤2^(w+2*l) ∧ M*q≤2^(w+2*l) := by
  have high : (2^l)^2*2^w=(2:ℕ)^(w+2*l) := by
    rw [←pow_mul,←pow_add,show l*2+w=w+2*l by omega]
  have big := Nat.pow_le_pow_left cap 2
  have le : M≤(2^l)^2 := cap.trans (Nat.le_self_pow (by decide) _)
  exact ⟨(Nat.mul_le_mul big bw).trans_eq high,(Nat.mul_le_mul le qw).trans_eq high⟩

#print axioms woodruff_scale
#print axioms woodruff_size

end FiveSeedForest
