import RueParity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_ratio (base : Q+E=c*2^r) (cp : 1≤c) (ep : 3≤E)
    (cap : 16384*E≤2^r) (fp : 0<F) (link : Q*F+1=2^(r+T)) :
    10≤T ∧ 2^T<c*F ∧ 16384*(c*F)<16384*2^T+F := by
  rw [pow_add] at link
  have key := congrArg (fun n => n*F) base
  change (Q+E)*F=c*2^r*F at key
  rw [add_mul,mul_comm c,mul_assoc] at key
  have low : 3≤E*F := ep.trans (Nat.le_mul_of_pos_right _ fp)
  have left : 2^T<c*F := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^r)
    omega
  have big := Nat.mul_le_mul_left (2^r) (show 2^T+1≤c*F by omega)
  rw [mul_add,mul_one] at big
  have high := Nat.mul_le_mul_right F cap
  rw [mul_assoc] at high
  have fl : 16384<F := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^r)
    rw [mul_comm _ 16384]
    omega
  have right : 16384*(c*F)<16384*2^T+F := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^r)
    rw [mul_add,mul_left_comm _ 16384,mul_left_comm (2^r) 16384]
    omega
  have : F≤c*F := Nat.le_mul_of_pos_left _ cp
  have : 2^10≤2^T := by omega
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp this,left,right⟩

#print axioms rue_ratio

end FiveSeedForest
