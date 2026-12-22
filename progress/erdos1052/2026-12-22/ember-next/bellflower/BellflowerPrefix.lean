import BellflowerCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem bell_prefix (dp : 1 < d) (lt : d < 2^j) (room : i ≤ j)
    (lo : X*2^i+2^i < 2^j-d) (hi : 2^j-d < X*2^i+2*2^i) :
    (d-1)/2^i+2+X=2^(j-i) := by
  have sp : 2^(j-i)*2^i=2^j := by rw [←pow_add,Nat.sub_add_cancel room]
  have hit : X < 2^(j-i) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^i))
    omega
  have prod : (2^(j-i)-X)*2^i=2^j-X*2^i := by rw [Nat.sub_mul,sp]
  have low : d-1+2^i < (2^(j-i)-X)*2^i := by rw [prod];omega
  have high : (2^(j-i)-X)*2^i ≤ d-1+2*2^i := by rw [prod];omega
  rw [lantana_div (by positivity) low high,Nat.sub_add_cancel hit.le]

theorem bell_even (ev : j%2=0) : 2^j%3=1 := by
  have md := (show 2^2 ≡ 1 [MOD 3] by decide).pow (j/2)
  rw [←pow_mul,one_pow,show 2*(j/2)=j by omega] at md
  exact md

theorem bell_mod (legal : Ivy (d-1)) (dp : 1 < d) (lt : d < 2^j) (ev : j%2=0)
    (eq : 2^u*(2^j-d)^2+1=d*(1+2*T^2)) : T%3=0 := by
  have dm : d%3=1 := by have := nerine_fifteen legal;omega
  have dd : (2^j-d)%3=0 := by have := bell_even ev;omega
  have step := congrArg (· % 3) eq
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod (2^j-d),dd,Nat.mul_mod d,dm,one_mul,Nat.mod_mod,
    Nat.add_mod 1,Nat.mul_mod 2 (T^2),Nat.pow_mod T] at step
  have := Nat.mod_lt T (by decide : 0<3)
  interval_cases T%3 <;> norm_num at step
  rfl

#print axioms bell_prefix
#print axioms bell_even
#print axioms bell_mod

end FiveSeedForest
