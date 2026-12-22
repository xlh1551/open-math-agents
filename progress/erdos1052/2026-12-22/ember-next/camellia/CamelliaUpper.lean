import CamelliaDecode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem camellia_upper_gain (H : NettleUpper e d f a j h q)
    (near : (2^j-d)*2^h≤2*2^j) (bits : xyrisBits (2^j-d)≤N) (ht : 3*h≤e) :
    6*h≤N*(N+1)+2*j+16 := by
  let D := 2^j-d
  let B := 2^(j-a)
  have bp : 0<B := by unfold B;positivity
  have qp : 0<q := by have := H.oq;omega
  have dp : 0<D := Nat.sub_pos_of_lt H.below
  have plus : 0<q*D+B-1 := by have := Nat.mul_pos qp dp;omega
  have main : D^2+(q*D+B-1)=q*2^j-1 := by
    have link := congrArg (fun x : ℕ => q*x) (show D+d=2^j by unfold D;have := H.below;omega)
    have id : D^2+B=d*q := H.first
    have sum : D^2+(q*D+B)=q*2^j := by nlinarith only [link,id]
    omega
  have lo := xyris_ones qp j
  rw [←main] at lo
  have both := lo.trans (xyris_add _ _)
  have wt : xyrisBits D≤N := bits
  have sqr := (xyris_square D).trans (Nat.mul_le_mul wt (Nat.add_le_add_right wt 1))
  have first : q*D*2^(3*h)<2^(2*j+7) := by
    calc
      _ = q*2^(2*h)*(D*2^h) := by rw [show 3*h=2*h+h by omega,pow_add];ring
      _ < 2^(j+6)*(2*2^j) := Nat.mul_lt_mul_of_lt_of_le H.limit near (by positivity)
      _ = _ := by rw [←pow_succ',←pow_add];congr 1;omega
  have second : B*2^(3*h)≤2^(2*j+7) := by
    unfold B
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by have := H.lt;have := H.split;omega)
  have prod : (q*D+B-1)*2^(3*h)<2^(2*j+8) := by
    have le := Nat.mul_le_mul_right (2^(3*h)) (Nat.sub_le (q*D+B) 1)
    rw [add_mul] at le
    rw [show 2*j+8=2*j+7+1 by omega,pow_succ 2 (2*j+7)]
    omega
  obtain ⟨_,small⟩ := rose_exp plus prod
  have := xyris_upper small
  omega

theorem camellia_size (bounds : u^2<(2*e-u)*(s-10)) (se : 2^s≤e)
    (gain : 6*h≤N*(N+1)+e+u+16) (bad : e+15<4*h+s) : 4*e<9*N^2 := by
  obtain ⟨sl,lo,small⟩ := xyris_narrow bounds se
  have bound := (xyris_scale sl).trans se
  have raw : 1900*e<4096*(N*(N+1)) := by omega
  have big : 30≤N := by
    by_contra! low
    have := Nat.mul_le_mul (show N≤29 by omega) (show N+1≤30 by omega)
    omega
  nlinarith only [raw,Nat.mul_le_mul_left N big,Nat.zero_le N]

#print axioms camellia_upper_gain
#print axioms camellia_size

end FiveSeedForest
