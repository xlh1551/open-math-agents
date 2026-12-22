import DahliaWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dahlia_extra (M : ℕ) (big : 128≤s) :
    89^(5*s/2)*(dahliaExtra M s).card≤2*117^(5*s/2) := by
  have le : (dahliaExtra M s).card≤2^(3*s/4+3)+(dahliaHigh s (s/2)).card := by
    unfold dahliaExtra
    exact (card_filter_le _ _).trans ((card_union_le _ _).trans_eq (by rw [card_range]))
  apply (Nat.mul_le_mul_left _ le).trans
  rw [mul_add,mul_comm _ (2^(3*s/4+3)),two_mul]
  exact Nat.add_le_add (dahlia_pad (by omega)) (dahlia_high (by omega))

theorem dahlia_estimate (size : 32≤M) (log : s=Nat.log 2 M) (big : 128≤s) :
    89^(5*s/2)*(dahliaBand M).card≤1024*117^(5*s/2) := by
  let t := 5*s/2
  have le : t≤M := by unfold t;have := wattle_room size;omega
  have bd : (wattleBand M t).card≤4*(wattleSet t).card :=
    magnolia_wide_card (by omega) _ (fun q hq => (wattle_set_small hq).le.trans
      (Nat.pow_le_pow_right (by decide) le))
  have extra := magnolia_wide_card (by omega : 3≤M) (dahliaExtra M s)
    (fun _ hq => (mem_filter.mp hq).2)
  unfold dahliaBand
  rw [←log]
  dsimp only
  rw [if_neg (by omega : ¬s<128)]
  apply (Nat.mul_le_mul_left _ ((card_union_le _ _).trans (Nat.add_le_add bd extra))).trans
  have right : 89^t*(dahliaExtra M s).card≤2*117^t := dahlia_extra M big
  change 89^t*_≤1024*117^t
  nlinarith only [dahlia_total t,right,Nat.zero_le (117^t)]

theorem dahlia_card (size : 32≤M) : (dahliaBand M).card^76≤2^760*M^75 := by
  let s := Nat.log 2 M
  by_cases small : s<128
  · have lt : M<2^128 := (Nat.lt_pow_succ_log_self (by decide : 1<2) M).trans_le
      (Nat.pow_le_pow_right (by decide) small)
    have lim : (dahliaBand M).card≤2^8*M := by
      unfold dahliaBand
      dsimp only
      rw [if_pos small,card_range]
      omega
    apply (Nat.pow_le_pow_left lim 76).trans
    rw [mul_pow,←pow_mul,show M^76=M*M^75 by rw [pow_succ' M 75],←mul_assoc]
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_left _ lt.le).trans (by decide)
  have bd := dahlia_estimate size rfl (by omega : 128≤s)
  have step := Nat.pow_le_pow_left bd 76
  rw [mul_pow,mul_pow,show (1024:ℕ)^76=2^760 by decide] at step
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(89^(5*s/2))^76)
  apply step.trans
  apply (Nat.mul_le_mul_left _ (wattle_ratio (s:=s) (by omega))).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (show M≠0 by omega)) 75))

#print axioms dahlia_extra
#print axioms dahlia_estimate
#print axioms dahlia_card

end FiveSeedForest
