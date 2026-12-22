import FernLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_room (size : 128≤M) : 8*Nat.log 2 M+72≤M := by
  have base (s : ℕ) (high : 7≤s) : 8*s+72≤2^s := by
    induction s,high using Nat.le_induction with
    | base => decide
    | succ s hs ih => rw [pow_succ];omega
  exact (base _ (Nat.le_log_of_pow_le (by decide : 1<2) (show 2^7≤M from size))).trans
    (Nat.pow_log_le_self 2 (by omega))

theorem fern_range (size : 128≤M) (hi : e≤200*M)
    (split : e=2*a+u) (eq : 2^u*elmDistance d (2^a)^2+1=d*q) (up : 0<u) (big : 1<q) (disc : q^2≤4*2^u) :
    u<8*Nat.log 2 M+72 ∧ q≤2^M ∧ Nat.sqrt (4*2^u)<q+2^(2*Nat.log 2 M+20) := by
  obtain ⟨base,bound,gap⟩ := fern_small big up eq disc
  let s := Nat.log 2 M
  have len : a/u+3<2^(s+8) := by
    have sm := Nat.div_le_self a u
    have cmp := Nat.lt_pow_succ_log_self (by decide : 1<2) M
    rw [pow_succ] at cmp
    unfold s
    rw [pow_add]
    omega
  have low : q<2^(4*s+36) := by
    apply bound.trans_lt
    apply (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left len (by decide : (4:ℕ)≠0))
      (by decide : 0<16)).trans_eq
    rw [show 16=2^4 by decide,←pow_mul,←pow_add,show 4+(s+8)*4=4*s+36 by omega]
  have width := base.trans_lt (Nat.pow_lt_pow_left low (by decide : (2:ℕ)≠0))
  rw [←pow_mul] at width
  have lim := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp width
  have room := fern_room size
  refine ⟨by unfold s at lim;omega,low.le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold s;omega)),gap.trans_lt ?_⟩
  apply Nat.add_lt_add_left
  apply (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left len (by decide : (2:ℕ)≠0))
    (by decide : 0<16)).trans_eq
  rw [show 16=2^4 by decide,←pow_mul,←pow_add,show 4+(s+8)*2=2*s+20 by omega]

#print axioms fern_room
#print axioms fern_range

end FiveSeedForest
