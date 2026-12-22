import GardeniaPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_high_cap (H : NettleUpper e d f a j h q)
    (res : d%8=1) (near : (2^j-d)*2^h≤2*2^j) (large : 7≤h) (ht : e+1=4*h)
    (small : j-a≤5) (high : 2^(j-a)<2*q) : q≤2^(j+2-2*h) := by
  have split := H.split
  have lt := H.lt
  have hj := H.hc
  have below := H.below
  have sharp := fern_strict H.high hj below res near
  have tight : 64*(2^j-d)<2^j := by
    have := Nat.mul_lt_mul_of_pos_left sharp (by decide : 0<64)
    rw [show 64=2^6 by decide,←pow_add] at this
    exact this.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have huge := Nat.pow_le_pow_right (by decide : 0<2) (show 14≤j by omega)
  let t := j+2-2*h
  have limit := Nat.pow_le_pow_right (by decide : 0<2) (show t≤4 by unfold t;omega)
  have cmp : (2^j-d)^2<2^t*2^j := by
    apply (Nat.pow_lt_pow_left sharp (by decide : (2:ℕ)≠0)).trans_le
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold t;omega)
  have rel : d*q<2^t*2^j+2*q := by rw [←H.first];omega
  by_contra! no
  have le : 2^t+1≤q := no
  have mul := Nat.mul_le_mul_left (d-2) le
  have size := Nat.mul_le_mul_right (2^j-d) limit
  have sub : 2^j-d+d=2^j := by omega
  have link : d=d-2+2 := by omega
  nlinarith only [rel,mul,size,tight,sub,congrArg (2^t * ·) sub,congrArg (· * q) link,congrArg (· * 2^t) link,
    limit,show 1000≤d by omega]

#print axioms gardenia_high_cap

end FiveSeedForest
