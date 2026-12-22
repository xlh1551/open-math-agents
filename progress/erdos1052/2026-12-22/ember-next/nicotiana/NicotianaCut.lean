import NicotianaRemainder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nicotiana_r (hn : Lilac T n) (kn : k+2≤n) (kp : 4≤k)
    (_lo : 2^(k-1)<x) (hi : x<2^k) (lead : 15*2^k≤16*x)
    (eq : T+x=2^(n-1)+F) (left : 4*2^n*F<2*x^2) :
    (n-k)%4=1 := by
  have small := Nat.pow_le_pow_right (by decide : 0<2) kn
  rw [pow_add] at small
  have tiny : 8*F<x := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    nlinarith only [left,Nat.mul_le_mul_right F (by omega : 4*x≤2^n)]
  have pp : 2^k=2^(k-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have pw : 2^(n-1)=2^(k-1)*2^(n-k) := by
    rw [←pow_add,show k-1+(n-k)=n-1 by omega]
  have ge : 2≤2^(n-k) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n-k)
  have rem : 2^(k-1)*(2^(n-k)-2)=2^(n-1)-2^k := by
    rw [Nat.mul_sub,←pw,←pp]
  have cut : T/2^(k-1)=2^(n-k)-2 := by
    have p : 0<2^(k-1) := by positivity
    have big := Nat.mul_le_mul_left (2^(k-1)) ge
    rw [←pw] at big
    have low : 2^(n-k)-2≤T/2^(k-1) := by
      rw [Nat.le_div_iff_mul_le p,mul_comm,rem]
      omega
    have high : T/2^(k-1)<2^(n-k)-2+1 := by
      rw [Nat.div_lt_iff_lt_mul p,add_mul,one_mul,mul_comm (2^(n-k)-2),rem]
      omega
    omega
  have even := dvd_pow_self 2 (show n-k≠0 by omega)
  have hit := hn.even (k-1) (by omega) (by omega)
  rw [cut] at hit
  have md : 2^(n-k)%15=2 := by omega
  rw [nerine_cycle] at md
  have small' := Nat.mod_lt (n-k) (by decide : 0<4)
  generalize (n-k)%4=r at md small' ⊢
  interval_cases r <;> first | decide | norm_num at md

#print axioms nicotiana_r

end FiveSeedForest
