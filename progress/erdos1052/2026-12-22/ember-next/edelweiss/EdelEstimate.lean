import EdelExtra

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def edelBand (M t : ℕ) :=
  laurelBand M (edelSet t) ∪ laurelBand M (dahliaExtra M (Nat.log 2 M))

theorem edel_estimate (size : 32≤M) (lo : 3*Nat.log 2 M≤t) (le : t≤M) :
    13^t*(edelBand M t).card≤2^23*16^t := by
  let s := Nat.log 2 M
  have bd : (laurelBand M (edelSet t)).card≤4*(edelSet t).card :=
    magnolia_wide_card (by omega) _ (fun q hq => (edel_set_small hq).le.trans
      (Nat.pow_le_pow_right (by decide) le))
  have extra := magnolia_wide_card (by omega : 3≤M) (dahliaExtra M s)
    (fun _ hq => (mem_filter.mp hq).2)
  have small : 13^t*(dahliaExtra M s).card≤8200*16^t := by
    apply (Nat.mul_le_mul_left _ (edel_extra M s)).trans
    rw [mul_left_comm,mul_comm (13^t)]
    exact Nat.mul_le_mul_left _ (edel_pad (by unfold s;omega))
  unfold edelBand
  apply (Nat.mul_le_mul_left _ ((card_union_le _ _).trans (Nat.add_le_add bd extra))).trans
  nlinarith only [edel_total t,small,Nat.zero_le (16^t)]

theorem edel_room (size : 32≤M) : 2*(13*Nat.log 2 M/4)≤M := by
  have base (s : ℕ) (high : 6≤s) : 13*s≤2*2^s := by
    induction s,high using Nat.le_induction with
    | base => decide
    | succ s hs ih => rw [pow_succ];omega
  have high := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^5≤M from size)
  by_cases low : Nat.log 2 M=5
  · omega
  have := base _ (by omega : 6≤Nat.log 2 M)
  have := Nat.pow_log_le_self 2 (show M≠0 by omega)
  omega

#print axioms edel_estimate
#print axioms edel_room

end FiveSeedForest
