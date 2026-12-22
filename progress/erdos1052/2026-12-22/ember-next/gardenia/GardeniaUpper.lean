import GardeniaDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_upper (H : NettleUpper e d f a j h q) (odd : Odd e)
    (res : d%8=1) (big : 25≤d) (high : 2^(j-a)<2*q)
    (near : (2^j-d)*2^h≤2*2^j) :
    j-a≤e+4-4*h+2 ∧ (j-a)^2<(2*e-(j-a))*(e+4-4*h) := by
  have height := fern_upper H odd res big high near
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
  let t := j+2-2*h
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
  have ap : 0<a := by
    by_contra! no
    have one := H.df
    rw [show e=j by omega] at one
    have := Nat.mul_le_mul_left d (show 2≤f from H.other)
    omega
  let g := e+4-4*h
  have gp : 3≤g := by unfold g;omega
  have ud : j-a≤g+2 := by unfold t at lim;unfold g;omega
  refine ⟨ud,?_⟩
  have sc : 2*e-(j-a)=j-a+4*a := by omega
  rw [sc]
  change (j-a)^2<(j-a+4*a)*g
  nlinarith only [Nat.mul_le_mul_left (j-a) ud,Nat.mul_le_mul_right g ap,ud,gp]

#print axioms gardenia_upper

end FiveSeedForest
