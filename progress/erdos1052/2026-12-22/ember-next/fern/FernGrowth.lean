import FernHit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_block : 16^2500≤(13:ℕ)^2500*2^749 := by decide +kernel

theorem fern_ratio (s : ℕ) :
    s^5*16^(10*s)≤13^(10*s)*2^(3*s+55) := by
  let k := s/1250
  let r := s%1250
  have eq : s=1250*k+r := by unfold k r;omega
  have bound : s≤2^(k+11) := by
    have le : k+1≤2^k := Nat.lt_two_pow_self
    rw [pow_add]
    unfold r at eq
    omega
  have term := Nat.pow_le_pow_left fern_block (5*k)
  have tail := Nat.pow_le_pow_left (by decide : 16^10≤(13:ℕ)^10*2^3) r
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at term tail
  have join := Nat.mul_le_mul term tail
  rw [←pow_add,mul_mul_mul_comm,←pow_add,←pow_add,
    show 2500*(5*k)+10*r=10*s by omega] at join
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left bound 5) join).trans
  rw [←pow_mul,mul_left_comm,←pow_add,show (k+11)*5+(749*(5*k)+3*r)=3*s+55 by omega]

theorem fern_power (s : ℕ) :
    (s*16^(2*s+20))^5≤(13^(2*s+20))^5*2^(3*s+85) := by
  have aux := Nat.pow_le_pow_left (by decide : 16^10≤(13:ℕ)^10*2^3) 10
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at aux
  have joint := Nat.mul_le_mul (fern_ratio s) aux
  rw [mul_assoc (s^5),←pow_add,mul_mul_mul_comm (13^(10*s)),←pow_add,←pow_add,
    show 10*s+10*10=(2*s+20)*5 by omega] at joint
  rw [mul_pow,←pow_mul,←pow_mul]
  exact joint

#print axioms fern_block
#print axioms fern_ratio
#print axioms fern_power

end FiveSeedForest
