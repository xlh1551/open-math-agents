import HibiscusDelta

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_pair (H : NettleUpper e d f a c h q)
    (near : 3*(2^c-d)*2^h<8*2^c) (high : 5≤h) (ha : h≤a+1)
    (wide : 2*h+2≤c) (hit : 2^h<2*q) : 3*h≤c+3 := by
  have below := H.below
  have low := H.low
  have large : 11*2^c≤12*d := by
    have := Nat.mul_le_mul_left (3*(2^c-d)) (show 32≤2^h from Nat.pow_le_pow_right (by decide : 0<2) high)
    omega
  have bl : 8*2^(c-a)≤2^c := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have dl : 4*2^c≤(2^c-d)^2 := by
    apply le_trans _ (Nat.pow_le_pow_left low 2)
    rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨_,cap⟩ := sage_qcap near H.first large bl dl below
  have cut : 2^(3*h)<2^(c+4) := by
    rw [show 3*h=h+h*2 by omega,pow_add,pow_mul,pow_add 2 c]
    have := Nat.mul_lt_mul_of_pos_right hit (by positivity : 0<(2^h)^2)
    nlinarith only [cap,this]
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cut
  omega

#print axioms hibiscus_pair

end FiveSeedForest
