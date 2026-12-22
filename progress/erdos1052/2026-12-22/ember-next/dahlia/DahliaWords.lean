import CamelliaResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def dahliaRes (k : ℕ) :=
  (wattleAll k).image (violetRead k) ∪ (wattleAll k).image (fun x => (x+1)%2^k)

noncomputable def dahliaHigh (s k : ℕ) :=
  (range (2^(s+5-k)) ×ˢ dahliaRes k).image (fun z => 2^k*z.1+z.2)

noncomputable def dahliaExtra (M s : ℕ) :=
  (range (2^(3*s/4+3)) ∪ dahliaHigh s (s/2)).filter (fun q => q≤2^M)

noncomputable def dahliaBand (M : ℕ) :=
  let s := Nat.log 2 M
  if s<128 then range (200*M+1)
  else wattleBand M (5*s/2) ∪ laurelBand M (dahliaExtra M s)

theorem dahlia_total (t : ℕ) : 89^t*(wattleSet t).card≤251*117^t := by
  induction t with
  | zero =>
    rw [wattleSet]
    exact (Nat.mul_le_mul_left _ card_image_le).trans ((wattle_all_count 0).trans (by decide))
  | succ t ih =>
    have le : (wattleSet (t+1)).card≤(wattleSet t).card+(wattleAll (t+1)).card := by
      rw [wattleSet]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    apply (Nat.mul_le_mul_left _ le).trans
    rw [mul_add]
    apply (Nat.add_le_add_left (wattle_all_count (t+1)) _).trans
    rw [pow_succ,pow_succ,mul_right_comm]
    omega


theorem dahlia_res (k : ℕ) : 89^k*(dahliaRes k).card≤120*117^k := by
  have le : (dahliaRes k).card≤(wattleAll k).card+(wattleAll k).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  apply (Nat.mul_le_mul_left _ le).trans
  rw [mul_add]
  have := wattle_all_count k
  omega

theorem dahlia_pad (gap : 3*a≤t) : 2^a*89^t≤117^t := by
  have one : 2*89^3≤(117:ℕ)^3 := by decide
  have step := Nat.pow_le_pow_left one a
  rw [mul_pow,←pow_mul,←pow_mul] at step
  have left := Nat.pow_le_pow_left (by decide : 89≤(117:ℕ)) (t-3*a)
  have both := Nat.mul_le_mul step left
  rwa [mul_assoc,←pow_add,←pow_add,Nat.add_sub_of_le gap] at both

theorem dahlia_high (gap : 3*(s+5-k+7)+k≤t) :
    89^t*(dahliaHigh s k).card≤117^t := by
  have le : (dahliaHigh s k).card≤2^(s+5-k)*(dahliaRes k).card := by
    unfold dahliaHigh
    exact card_image_le.trans_eq (by rw [card_product,card_range])
  have small : 89^k*(dahliaRes k).card≤2^7*117^k :=
    (dahlia_res k).trans (Nat.mul_le_mul_right _ (by decide))
  apply (Nat.mul_le_mul_left _ le).trans
  calc
    _ = (2^(s+5-k)*89^(t-k))*(89^k*(dahliaRes k).card) := by
      rw [←mul_assoc _ (89^k),mul_assoc _ (89^(t-k)),←pow_add,Nat.sub_add_cancel (by omega : k≤t)]
      ring
    _ ≤ (2^(s+5-k)*89^(t-k))*(2^7*117^k) := Nat.mul_le_mul_left _ small
    _ = (2^(s+5-k+7)*89^(t-k))*117^k := by rw [pow_add _ _ 7];ring
    _ ≤ 117^(t-k)*117^k := Nat.mul_le_mul_right _ (dahlia_pad (by omega))
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel (by omega : k≤t)]

#print axioms dahlia_total
#print axioms dahlia_res
#print axioms dahlia_pad
#print axioms dahlia_high

end FiveSeedForest
