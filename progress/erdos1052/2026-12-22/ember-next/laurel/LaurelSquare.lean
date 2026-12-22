import AcaciaDistance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem laurel_square (df : d*f=2^e+1) (split : e=a+c) (lt : a<c)
    (excess : d+2^(c-a)*f=2*2^c+q) :
    elmDistance d (2^(c-a)*f)^2+4*2^(c-a)=4*2^c*q+q^2 := by
  have prod : 2^(c-a)*(d*f)=(2^c)^2+2^(c-a) := by
    rw [df,mul_add,mul_one,←pow_add,show c-a+e=c*2 by omega,pow_mul]
  nlinarith only [yew_square d (2^(c-a)*f),prod,congrArg (fun x => x^2) excess]

theorem laurel_odd (odd : Odd q) (link : z^2+4*2^u=4*2^c*q+q^2) : Odd z := by
  have odd2 : Odd (q^2) := odd.pow
  rw [mul_assoc 4] at link
  have := Nat.odd_iff.mp odd2
  have mod2 : z^2%2=1 := by omega
  rw [sq,Nat.mul_mod] at mod2
  apply Nat.odd_iff.mpr
  by_contra! h
  rw [show z%2=0 by omega] at mod2
  norm_num at mod2

theorem laurel_lower (qp : 0<q) (le : u<c) (link : z^2+4*2^u=4*2^c*q+q^2) :
    2^c≤z^2 := by
  have fit := Nat.pow_le_pow_right (by decide : 0<2) (show u+1≤c by omega)
  rw [pow_succ] at fit
  have := Nat.mul_le_mul_left (4*2^c) (show 1≤q by omega)
  omega

theorem laurel_short (size : 7≤M) (cap : q≤M) (bound : 2^u≤2*q^2) : u<M := by
  have room : 2*M^2<2^M := by
    clear cap
    induction M, size using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith only [hn,ih,Nat.mul_le_mul_left n hn]
  have le := Nat.pow_le_pow_left cap 2
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)

theorem laurel_error (size : 3≤M) (cap : q≤M) (small : u<M) :
    q^2+4*2^u≤2^(3*M) := by
  have one := Nat.lt_two_pow_self (n:=M)
  have first := Nat.pow_le_pow_left (cap.trans one.le) 2
  rw [←pow_mul] at first
  have next := Nat.pow_le_pow_right (by decide : 0<2) (show u+2≤M*2 by omega)
  rw [pow_add] at next
  have total := Nat.pow_le_pow_right (by decide : 0<2) (show M*2+1≤3*M by omega)
  rw [pow_succ] at total
  omega

#print axioms laurel_square
#print axioms laurel_odd
#print axioms laurel_lower
#print axioms laurel_short
#print axioms laurel_error

end FiveSeedForest
