import EdelCandidate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- T selects the reading length in the block with M = 2^k. -/
noncomputable def edelAccum (T : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => range 3201
  | k+1 => if k<5 then edelAccum T k else edelAccum T k ∪ edelBand (2^k) (T k)

theorem edel_union_bound (A B : Finset ℕ) (j : ℕ)
    (left : A.card^a≤2^c*(2^j)^b) (right : B.card^a≤2^d*(2^j)^b)
    (step : 9^a≤5^a*2^b) (first : 9^a*2^d≤4^a*2^c*2^b) :
    (A ∪ B).card^a≤2^c*(2^(j+1))^b := by
  have le := card_union_le A B
  rw [pow_succ,mul_pow]
  by_cases small : 4*A.card≤5*B.card
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<4^a)
    rw [←mul_pow]
    apply (Nat.pow_le_pow_left (show 4*(A ∪ B).card≤9*B.card by omega) a).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ right).trans
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ first).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<5^a)
  rw [←mul_pow]
  apply (Nat.pow_le_pow_left (show 5*(A ∪ B).card≤9*A.card by omega) a).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul step left).trans_eq (by ring)

theorem edel_accum_card (T : ℕ → ℕ) (block : ∀k,5≤k →
    (edelBand (2^k) (T k)).card^a≤2^d*(2^k)^b)
    (base : 3201^a≤2^c) (step : 9^a≤5^a*2^b) (first : 9^a*2^d≤4^a*2^c*2^b)
    (l : ℕ) : (edelAccum T l).card^a≤2^c*(2^l)^b := by
  induction l with
  | zero => simpa only [edelAccum,card_range,pow_zero,one_pow,mul_one] using base
  | succ k ih =>
    rw [edelAccum]
    split
    · exact ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤k+1)) b))
    exact edel_union_bound _ _ _ ih (block k (by omega)) step first

#print axioms edel_union_bound
#print axioms edel_accum_card

end FiveSeedForest
