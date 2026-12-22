import EdelRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem edel_half (k : ℕ) : 117^k≤89^k*2^((k+1)/2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<2
    · interval_cases k <;> decide
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2≤k)
    have z := Nat.mul_le_mul (ih n (by omega)) (by decide : 117^2≤89^2*2)
    rw [pow_add,pow_add 89,show (n+2+1)/2=(n+1)/2+1 by omega,pow_succ]
    exact z.trans_eq (by ring)

theorem edel_res (k : ℕ) : (dahliaRes k).card≤2^(7+(k+1)/2) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<89^k)
  apply (dahlia_res k).trans
  apply (Nat.mul_le_mul (show 120≤2^7 by decide) (edel_half k)).trans
  rw [pow_add 2 7,mul_left_comm]

theorem edel_extra (M s : ℕ) : (dahliaExtra M s).card≤8200*2^(3*s/4) := by
  let k := s/2
  have le : (dahliaExtra M s).card≤2^(3*s/4+3)+(dahliaHigh s k).card := by
    unfold dahliaExtra
    exact (card_filter_le _ _).trans ((card_union_le _ _).trans_eq (by rw [card_range]))
  have high : (dahliaHigh s k).card≤2^(s+5-k)*(dahliaRes k).card := by
    unfold dahliaHigh
    exact card_image_le.trans_eq (by rw [card_product,card_range])
  have bd := high.trans (Nat.mul_le_mul_left _ (edel_res k))
  rw [←pow_add] at bd
  have z := bd.trans (Nat.pow_le_pow_right (by decide : 0<2)
    (show s+5-k+(7+(k+1)/2)≤3*s/4+13 by unfold k;omega))
  apply le.trans
  apply (Nat.add_le_add_left z _).trans
  rw [pow_add _ _ 3,pow_add _ _ 13]
  omega

theorem edel_pad (gap : 4*a≤t) : 2^a*13^t≤16^t := by
  have one : 2*13^4≤(16:ℕ)^4 := by decide
  have step := Nat.pow_le_pow_left one a
  rw [mul_pow,←pow_mul,←pow_mul] at step
  have left := Nat.pow_le_pow_left (by decide : 13≤(16:ℕ)) (t-4*a)
  have both := Nat.mul_le_mul step left
  rwa [mul_assoc,←pow_add,←pow_add,Nat.add_sub_of_le gap] at both

#print axioms edel_half
#print axioms edel_res
#print axioms edel_extra
#print axioms edel_pad

end FiveSeedForest
