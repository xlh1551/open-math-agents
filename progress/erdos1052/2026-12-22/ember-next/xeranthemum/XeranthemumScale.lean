import XeranthemumSparse

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xer_growth (lo : 19≤s) :
    100*(5*s+14)^2≤3*2^s := by
  induction s, lo using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith only [ih,hn,Nat.mul_le_mul_right n hn]

theorem xer_span (big : 524599≤e) (log : s=Nat.log 2 e)
    (low : 3≤g) (near : 223*u<e) (quad : 2*u^2<(3*e+u)*g)
    (val : H=(u+s)/2+2*p+7) (small : p≤s) :
    9*H^2<4*e*g := by
  have up : 100*u^2≤151*e*g := by
    nlinarith only [quad,Nat.mul_le_mul_right g (show 50*u≤e by omega)]
  have sl : 19≤s := by rw [log];exact Nat.le_log_of_pow_le (by decide) (by omega)
  have bound := (xer_growth sl).trans
    (Nat.mul_le_mul low (show 2^s≤e by rw [log];exact Nat.pow_log_le_self 2 (by omega)))
  have total := Nat.pow_le_pow_left (show 2*H≤u+(5*s+14) by omega) 2
  have cross : 24*u*(5*s+14)≤u^2+144*(5*s+14)^2 := by
    nlinarith only [sq_nonneg ((u:ℤ)-12*(5*s+14:ℤ))]
  nlinarith only [total,up,bound,cross,Nat.mul_le_mul_left e low,big]

theorem xer_scale {S : Finset ℕ}
    (near : 223*u<e) (lg : 16384*s≤e)
    (length : e≤4*L+2*u+1) (val : H=(u+s)/2+2*p+7)
    (reg : 5*(u+s)+4*p+12≤L → XerMarked L H S) :
    e^2<288*2^S.card*H^2 := by
  by_cases room : 5*(u+s)+4*p+12≤L
  · have size := xer_size (by omega : 0<H) (reg room)
    have le := Nat.pow_le_pow_left (show e≤4*(L+3*H) by omega) 2
    nlinarith only [le,size]
  have small : e<12*H := by omega
  have ne : 1≤2^S.card := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith only [Nat.pow_lt_pow_left small (by decide : (2:ℕ)≠0),
    Nat.mul_le_mul_right (H^2) ne,Nat.zero_le (H^2)]

#print axioms xer_growth
#print axioms xer_span
#print axioms xer_scale

end FiveSeedForest
