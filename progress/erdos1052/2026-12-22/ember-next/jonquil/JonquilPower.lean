import JonquilPosition

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jon_high (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (le : t≤v) :
    (q:ℤ)≠2^(2*bayWidth d-e)+(1-2^v)^2 ∧
    (q:ℤ)≠2^(2*bayWidth d-e)+(1+2^v)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have plus := haw_upper_power (R:=(2:ℤ)^k) (k:=k) bad upper H (by simp [Int.natAbs_pow])
  have minus := haw_upper_power (R:=-((2:ℤ)^k)) (k:=k) bad upper H (by simp [Int.natAbs_pow])
  rw [mul_neg,sub_neg_eq_add] at minus
  rw [pow_add (2:ℤ) t k]
  exact ⟨plus,minus⟩

theorem jon_low (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (lt : v<t) :
    q≠2^(2*bayWidth d-e)+(2^v-1)^2 ∧
    q≠2^(2*bayWidth d-e)+(2^v+1)^2 := by
  have time := H.time
  rcases lt_or_ge v 2 with sm|big
  · interval_cases v
    · have odd := H.high.oq
      have even := pow_dvd_pow 2 (show 1≤2*bayWidth d-e by omega)
      change 2∣2^(2*bayWidth d-e) at even
      change q≠2^(2*bayWidth d-e)+0 ∧ q≠2^(2*bayWidth d-e)+4
      omega
    have off := (haw_elder bad upper H).off
    have no := jon_nine H lt
    rw [add_comm 1] at off
    exact ⟨off,no⟩
  exact ⟨jon_minus bad upper H lt big,jon_plus H lt big⟩

#print axioms jon_high
#print axioms jon_low

end FiveSeedForest
