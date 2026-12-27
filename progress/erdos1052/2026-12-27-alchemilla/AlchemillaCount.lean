import AlchemillaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P R T X Y a b c d h i j k m n p q r s t u v w x y z : ℕ}

theorem alc_count (top : H<2^(s+1))
    (enough : m*(s+1)+(x+1)*(m+1)≤2*a*(m+1))
    (many : (2^a)^2≤2*(alcPairs P X Y (2^a)).card)
    (fibers : ∀ E ∈ (alcPairs P X Y (2^a)).image (alcNorm P X Y),
      ((alcPairs P X Y (2^a)).filter fun z => alcNorm P X Y z=E).card≤2^x) :
    H^m≤((alcPairs P X Y (2^a)).image (alcNorm P X Y)).card^(m+1) := by
  let A := alcPairs P X Y (2^a)
  let W := A.image (alcNorm P X Y)
  have base : A.card≤W.card*2^x := by
    rw [card_eq_sum_card_image (alcNorm P X Y) A]
    exact (sum_le_sum fibers).trans (by simp [W,A])
  have pairs : (2^a)^2≤W.card*2^(x+1) := by
    rw [pow_succ]
    exact many.trans ((Nat.mul_le_mul_left 2 base).trans_eq (by ring))
  have up : H^m*(2^(x+1))^(m+1)≤(W.card*2^(x+1))^(m+1) := by
    calc
      _ ≤ (2^(s+1))^m*(2^(x+1))^(m+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left top.le _)
      _ = 2^(m*(s+1)+(x+1)*(m+1)) := by rw [←pow_mul,←pow_mul,←pow_add,mul_comm (s+1)]
      _ ≤ 2^(2*a*(m+1)) := Nat.pow_le_pow_right (by decide) enough
      _ = ((2^a)^2)^(m+1) := by rw [←pow_mul,←pow_mul];congr 1;ring
      _ ≤ _ := Nat.pow_le_pow_left pairs _
  rw [mul_pow] at up
  exact Nat.le_of_mul_le_mul_right up (by positivity)

#print axioms alc_count

end FiveSeedForest
