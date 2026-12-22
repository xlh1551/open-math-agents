import LantanaUnique

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure LantanaBand (d j a D k q : ℕ) : Prop where
  legal : Ivy (d-1)
  pos : 0<d
  sum : d+D=2^j
  room : a<j
  large : 4≤a
  low : 2^a≤D
  high : D<2*2^a
  below : 2^k*D^2<q*(2^a)^2
  above : q*(2^a)^2<2^k*D^2+(2^a)^2

theorem lantana_bound (H : LantanaBand d j a D k q) :
    2^k<q ∧ q≤2^(k+2) := by
  constructor
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((2^a)^2))
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H.low 2)).trans_lt H.below
  by_contra! bad
  rw [pow_add] at bad
  have up := Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left H.high.le 2)
  have dn := Nat.mul_le_mul_right ((2^a)^2) (show 2^k*2^2+1≤q from bad)
  nlinarith only [H.above,up,dn]

theorem lantana_middle (H : LantanaBand d j a D k q)
    (lo : 3*2^k+2≤2*q) (hi : 4*q≤9*2^k) : False := by
  rcases lantana_interval H.legal H.pos H.sum H.room H.large with small|big
  · have cmp : 2*D^2≤3*(2^a)^2 := by
      nlinarith only [Nat.pow_le_pow_left small.le 2,Nat.zero_le ((2^a)^2)]
    nlinarith only [H.above,Nat.mul_le_mul_left (2^k) cmp,Nat.mul_le_mul_right ((2^a)^2) lo]
  have cmp := Nat.pow_le_pow_left big 2
  nlinarith only [H.below,Nat.mul_le_mul_left (2^k) cmp,Nat.mul_le_mul_right ((2^a)^2) hi]

#print axioms lantana_bound
#print axioms lantana_middle

end FiveSeedForest
