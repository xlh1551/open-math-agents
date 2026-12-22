import VioletPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem violet_room (size : 32≤M) : 4*Nat.log 2 M<M := by
  have base (s : ℕ) (high : 5≤s) : 4*s<2^s := by
    induction s,high using Nat.le_induction with
    | base => decide
    | succ s hs ih => rw [pow_succ];omega
  exact (base _ (Nat.le_log_of_pow_le (by decide : 1<2) (show 2^5≤M from size))).trans_le
    (Nat.pow_log_le_self 2 (by omega))

theorem violet_log (ep : 0<e) (hi : e≤200*M) : Nat.log 2 e≤Nat.log 2 M+8 := by
  have top : e<2^(Nat.log 2 M+9) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1<2) M
    rw [pow_succ] at this
    rw [pow_add]
    omega
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow ep.ne' top)

theorem violet_cap (H : PeonyLower e d a h u q) (seven : 7≤d)
    (near : (2^a-d)*2^h≤2*2^a) :
    q*2^(2*h)<2^(a+u+3) := by
  have hp := H.high
  have close : elmDistance d (2^a)*2^(h-1)≤2^a := by
    rw [show elmDistance d (2^a)=2^a-d by have := H.below;unfold elmDistance;omega]
    apply le_of_mul_le_mul_right _ (by decide : 0<2)
    rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega : 1≤h),mul_comm (2^a)]
    exact near
  have two := H.first
  rw [show 2^a-d=elmDistance d (2^a) by have := H.below;unfold elmDistance;omega] at two
  have qp : 0<q := by by_contra! no;rw [show q=0 by omega,mul_zero] at two;omega
  have big : 3<d*q := by have := Nat.le_mul_of_pos_right d qp;omega
  have cap := Nat.mul_lt_mul_of_pos_right (rose_low_cap two close (by omega) big)
    (by decide : 0<2^2)
  rw [mul_assoc,←pow_add,←pow_add,show 2*(h-1)+2=2*h by omega] at cap
  exact cap

theorem violet_gap (H : PeonyLower e d a h u q) (lo : 100*M<e) (hi : e≤200*M)
    (away : e∉violetBand M) (size : 32≤M) (legal : Ivy (d-1))
    (low : 2*q≤2^u) (cap : q*2^(2*h)<2^(a+u+3))
    (up : 0<u) (fail : e+15<4*h+Nat.log 2 e) :
    2^(2*Nat.log 2 M)≤q ∧ 4*h+4*Nat.log 2 M≤e+u+4 ∧ 3*Nat.log 2 M+4≤u := by
  obtain ⟨f,df⟩ := H.dvd
  have split := H.split
  have c : e=a+(a+u) := by omega
  have lim : 2^(2*Nat.log 2 M)≤q := by
    apply violet_large lo hi away (violet_room size) ((mul_comm f d).trans df.symm) c
      (by omega) H.big H.below legal
    · rw [Nat.add_sub_cancel_left,show elmDistance d (2^a)=2^a-d by
        have := H.below;unfold elmDistance;omega]
      exact H.first
    rwa [Nat.add_sub_cancel_left]
  have bound := (Nat.mul_le_mul_right (2^(2*h)) lim).trans_lt cap
  rw [←pow_add] at bound
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp bound
  have := violet_log (by omega) hi
  exact ⟨lim,by omega,by omega⟩

#print axioms violet_room
#print axioms violet_log
#print axioms violet_cap
#print axioms violet_gap

end FiveSeedForest
