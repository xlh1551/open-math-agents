import UlexHigh

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ulex_low (H : NettleUpper e d f a c h q)
    (near : 3*(2^c-d+1)*2^h<8*2^c) (high : h=3) (wide : 2*h+2≤c) :
    (c-a)^2<(2*e-(c-a))*(e+6-4*h) := by
  have df := H.df
  have split := H.split
  have lt := H.lt
  have fp : 3≤f := ((rose_parity ((mul_comm f d).trans df) (by omega)).resolve_right
    (by have := H.other;omega)).2
  rw [high] at near
  have ap : 2≤a := by
    by_contra! no
    have := Nat.pow_le_pow_right (by decide : 0<2) (show e≤c+1 by omega)
    rw [pow_succ] at this
    have := Nat.mul_le_mul_left d fp
    omega
  have large : 8≤c := by omega
  have d1 : 8*a+c≤a*c+8 := by
    have m := Nat.mul_le_mul_right (a-1) large
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_comm c a] at m
    omega
  have st := congrArg (fun i : ℕ => i^2) (show c-a+a=c by omega)
  have mt := congrArg (fun i : ℕ => i*a) (show c-a+a=c by omega)
  have res := congrArg (fun i : ℕ => (3*a+c)*i) (show e+6-4*h+6=a+c by omega)
  rw [show 2*e-(c-a)=3*a+c by omega]
  nlinarith only [res,st,mt,d1,ap,Nat.zero_le (a^2)]

#print axioms ulex_low

end FiveSeedForest
