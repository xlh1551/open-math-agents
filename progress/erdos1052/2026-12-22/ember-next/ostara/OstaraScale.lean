import OstaraData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ostara_scaled (H : Ostara x z T n k F b r y l a E) :
    4*2^b*y*(2^k+x)<4*(2^k)^2*E ∧
      4*(2^k)^2*E<4*2^b*y*(2^k+x)+5*(2^k)^2 := by
  rw [←H.scale]
  have p : 0<2*2^b := by positivity
  constructor
  · nlinarith only [Nat.mul_lt_mul_of_pos_left H.el p]
  nlinarith only [Nat.mul_lt_mul_of_pos_left H.eh p]

theorem ostara_room (H : Ostara x z T n k F b r y l a E) : a+3≤b := by
  have ar := H.ar
  have ob := H.ob
  by_contra! no
  have small := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b≤a+1)
  rw [pow_succ] at small
  have yn : 2^b*y≤2*2^k := by
    rw [H.kl,pow_add]
    nlinarith only [Nat.mul_le_mul small H.yh.le]
  have xx : 2^k+x≤2*2^k := by have := H.top;omega
  have upper := Nat.mul_le_mul yn xx
  have lower := Nat.mul_le_mul_left ((2^k)^2) (ostara_min H)
  nlinarith only [upper,lower,(ostara_scaled H).2,Nat.zero_le ((2^k)^2)]

theorem ostara_coarse (H : Ostara x z T n k F b r y l a E) : E<y := by
  have rp := H.rp
  have le := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤r+1)
  have qk : 64*2^b≤2^k := by rw [H.kb,pow_add];exact Nat.mul_le_mul_right _ le
  have xx : 2^k+x≤2*2^k := by have := H.top;omega
  have upper := Nat.mul_le_mul (Nat.mul_le_mul_right y qk) xx
  have lower := Nat.mul_le_mul_left ((2^k)^2) H.yp
  apply Nat.lt_of_mul_lt_mul_left (a:=(2^k)^2)
  nlinarith only [upper,lower,(ostara_scaled H).2,Nat.zero_le ((2^k)^2)]

#print axioms ostara_scaled
#print axioms ostara_room
#print axioms ostara_coarse

end FiveSeedForest
