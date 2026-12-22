import BellflowerRoots

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Z : ℕ}

theorem bell_between (bp : 0 < B) (zp : 0 < Z) (up : 0 < U)
    (lo : U ≤ 2*T) (hi : T < U) (tiny : R < B*Z^2)
    (eq : B*D^2+R=B*Z^2*((4*U*T)^2+8*U^2)) :
    4*U*T*Z+Z < D ∧ D < 4*U*T*Z+2*Z := by
  obtain ⟨left,right⟩ := bell_edges up lo hi
  have low := Nat.mul_le_mul_left (B*Z^2) left
  have high := Nat.mul_lt_mul_of_pos_left right (show 0 < B*Z^2 by positivity)
  rw [←eq,mul_add,mul_one] at low
  rw [←eq] at high
  constructor
  · by_contra! no
    have cmp := Nat.mul_le_mul_left B (Nat.pow_le_pow_left no 2)
    rw [show B*(4*U*T*Z+Z)^2=B*Z^2*(4*U*T+1)^2 by ring] at cmp
    omega
  · by_contra! no
    have cmp := Nat.mul_le_mul_left B (Nat.pow_le_pow_left no 2)
    rw [show B*(4*U*T*Z+2*Z)^2=B*Z^2*(4*U*T+2)^2 by ring] at cmp
    omega

theorem bell_balance (H : PeonyLower e d j h u q)
    (length : j=u+2*i+2*k+3) (square : q=1+2*T^2) :
    2^u*(2^j-d)^2+(q*(2^j-d)+1) =
      2^u*(2^i)^2*((4*2^k*T)^2+8*(2^k)^2) := by
  have prod : 2^j=2^u*(2^i)^2*(2^k)^2*8 := by
    rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
    congr 1
    omega
  calc
    _ = d*q+q*(2^j-d) := by rw [←H.first];ring
    _ = q*2^j := by rw [mul_comm d,←mul_add,Nat.add_sub_of_le H.below.le]
    _ = _ := by rw [prod,square];ring

#print axioms bell_between
#print axioms bell_balance

end FiveSeedForest
