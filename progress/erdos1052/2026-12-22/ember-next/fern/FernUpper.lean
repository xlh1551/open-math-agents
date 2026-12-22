import FernResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_upper (H : NettleUpper e d f a j h q) (odd : Odd e)
    (res : d%8=1) (big : 25≤d) (high : 2^(j-a)<2*q)
    (near : (2^j-d)*2^h≤2*2^j) : 4*h≤e+1 := by
  by_contra! bad
  have parity := Nat.odd_iff.mp odd
  have split := H.split
  have lt := H.lt
  have hj := H.hc
  have ht := H.high
  have below := H.below
  have sharp := fern_strict ht hj below res near
  have tight : 4*(2^j-d)<2^j := by
    have := Nat.mul_lt_mul_of_pos_left sharp (by decide : 0<4)
    rw [show 4=2^2 by decide,←pow_add] at this
    exact this.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let t := (j-a+1)/2
  have cmp : (2^j-d)^2<2^t*2^j := by
    apply (Nat.pow_lt_pow_left sharp (by decide : (2:ℕ)≠0)).trans_le
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold t;omega)
  have rel : d*q<2^t*2^j+2*q := by rw [←H.first];omega
  have small : q<2*2^t := by
    by_contra! no
    have b := Nat.mul_le_mul_left (d-2) no
    have step : 2^j+4≤2*d := by omega
    have link : d=(d-2)+2 := by omega
    have right := Nat.mul_le_mul_right (2^t) step
    nlinarith only [rel,b,right,congrArg (· * q) link,congrArg (· * 2^t) link]
  have lim : j-a<2+t := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    omega
  have oq := H.oq
  rcases (show j-a=1 ∨ j-a=3 by unfold t at lim;omega) with one|three
  · rw [one] at high
    rw [show t=1 by unfold t;omega] at small rel
    rw [show q=3 by omega] at rel
    omega
  rw [three] at high
  rw [show t=2 by unfold t;omega] at small
  have same := H.ex
  rw [three] at same
  have := dvd_pow_self 2 (by omega : j≠0)
  have dv : 8∣2^j := pow_dvd_pow 2 (by omega : 3≤j)
  omega

#print axioms fern_upper

end FiveSeedForest
