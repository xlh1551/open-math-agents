import NicotianaHead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nicotiana_edge (dv : 8∣N) (lo : N+2≤2*z) (hi : 32*z≤17*N)
    (left : 4*N*T<2*z^2) (right : 2*z^2<4*N*T+5*N) :
    N≤8*T ∧ 16*T<3*N := by
  constructor
  · by_contra! no
    have sqr := Nat.pow_le_pow_left lo 2
    have neg := Nat.mul_le_mul_left N (by omega : 8*T+8≤N)
    nlinarith only [sqr,neg,right]
  have sqr := Nat.pow_le_pow_left hi 2
  apply Nat.lt_of_mul_lt_mul_left (a:=N)
  nlinarith only [left,sqr,Nat.zero_le (N^2)]

theorem nicotiana_quarter (H : Mallow x z T n) (kn : k<n) (lead : 15*2^k≤16*x) :
    k+2≤n := by
  by_contra! no
  have np := H.np
  have xh := H.xh
  have sum := H.sum
  have val : 2^n=2^k*2 := by rw [←pow_succ,show k+1=n by omega]
  have pow : 2^n=16*2^(n-4) := by
    rw [show (16:ℕ)=2^4 by decide,←pow_add,Nat.add_sub_of_le (by omega)]
  have edge := nicotiana_edge (by omega) (by omega : 2^n+2≤2*z)
    (by omega) H.left H.right
  exact nicotiana_no_two H.ht (by omega : n-4+4≤n) (by omega) (by omega)

#print axioms nicotiana_edge
#print axioms nicotiana_quarter

end FiveSeedForest
