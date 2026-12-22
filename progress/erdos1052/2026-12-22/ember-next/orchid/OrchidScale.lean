import OrchidWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem orchid_scale (band : LantanaBand d j a D k q) (ma : k+2≤a) :
    let Y := 2^(k+2)
    let w := D/2^(a-(k+2))
    w^2<4*Y*q ∧ 4*Y*q<w^2+8*Y := by
  intro Y w
  let Z := 2^(a-(k+2))
  have zp : 0<Z := by unfold Z;positivity
  have eq : 2^a=Y*Z := by unfold Y Z;rw [←pow_add,Nat.add_sub_of_le ma]
  have y : Y=4*2^k := by unfold Y;rw [pow_add];ring
  have hi := band.high
  have l := band.below
  have r := band.above
  rw [eq] at hi l r
  have wlt : w<2*Y := (Nat.div_lt_iff_lt_mul zp).mpr (by rwa [mul_assoc])
  obtain ⟨low,high⟩ := nerine_floor D zp
  change w*Z≤D at low
  change D<(w+1)*Z at high
  have kp : 0<2^k := by positivity
  have pos : 0<2^k*Z^2 := by positivity
  have e : q*(Y*Z)^2=4*Y*q*(2^k*Z^2) := by rw [y];ring
  have f : (Y*Z)^2=4*Y*(2^k*Z^2) := by rw [y];ring
  rw [e] at l r
  rw [f] at r
  constructor
  · apply lt_of_mul_lt_mul_right _ pos.le
    rw [show w^2*(2^k*Z^2)=2^k*(w*Z)^2 by ring]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2)).trans_lt l
  have big := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left high (by decide : 2≠0)) kp
  have next : 4*Y*q<(w+1)^2+4*Y := by
    apply lt_of_mul_lt_mul_right _ pos.le
    rw [add_mul,show (w+1)^2*(2^k*Z^2)=2^k*((w+1)*Z)^2 by ring]
    exact r.trans (Nat.add_lt_add_right big _)
  nlinarith only [next,wlt]

#print axioms orchid_scale

end FiveSeedForest
