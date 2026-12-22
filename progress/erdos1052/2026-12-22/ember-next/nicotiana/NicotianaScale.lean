import NicotianaCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Nico (x z T n k F b r : ℕ) : Prop extends Mallow x z T n where
  kp : 5≤k
  ok : k%2=1
  rp : 5≤r
  rr : r%4=1
  gap : n=k+r
  lead : 15*2^k≤16*x
  top : x<2^k
  fp : 0<F
  sumF : T+x=2^(n-1)+F
  fl : 4*2^n*F<2*x^2
  fr : 2*x^2<4*2^n*F+5*2^n
  bp : 1≤b
  ob : b%2=1
  kb : k=r+1+b
  scale : 2*2^n*2^b=(2^k)^2
  fq : F<2^b

theorem nicotiana_scale (H : Mallow x z T n) : ∃ k F b r, Nico x z T n k F b r := by
  obtain ⟨k,kp,kn,hi,lead⟩ := nicotiana_head H
  have room := nicotiana_quarter H kn lead
  obtain ⟨F,fp,eq,fl,fr⟩ := nicotiana_remainder H
  have pp : 2^k=2^(k-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have rr := nicotiana_r H.ht room kp (by omega) hi lead eq fl
  have en := H.en
  have less : 2*2^n*F<(2^k)^2 := by nlinarith only [fl,Nat.pow_le_pow_left hi.le 2]
  have ne : 2^(n+1)<2^(k*2) := by
    rw [pow_succ',pow_mul]
    exact (Nat.le_mul_of_pos_right _ fp).trans_lt less
  have size := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ne
  let b := 2*k-n-1
  have beq : k=n-k+1+b := by unfold b;omega
  have sc : 2*2^n*2^b=(2^k)^2 := by
    rw [←pow_succ',←pow_add,←pow_mul,show n+1+b=k*2 by omega]
  rw [←sc] at less
  exact ⟨k,F,b,n-k,H,by omega,by omega,by omega,rr,by omega,lead,hi,fp,eq,fl,fr,
    by omega,by omega,beq,sc,Nat.lt_of_mul_lt_mul_left less⟩

#print axioms nicotiana_scale

end FiveSeedForest
