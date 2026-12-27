import CannaPaid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n b E d i F j k t : ℕ} {S : Finset ℕ}

-- If the closest dyadic approximation overshot the odd payment, its
-- overshoot would be at least one entire unit of size 2^j.
theorem cnn_binary {A M : ℕ} (big : 4*M ≤ A) (odd : Odd M) (pos : 1 < M)
    (low : (A-1)*2^k < A*F) (ceil : F ≤ 2^j*M) : 2^k + 2^j ≤ 2^j*M := by
  by_cases le : k ≤ j
  · have pp := Nat.pow_le_pow_right (by decide : 0<2) le
    have bound := Nat.mul_le_mul_left (2^j) (show 2 ≤ M by omega)
    omega
  let u := 2^(k-j)
  have eq : 2^k = (2:ℕ)^j*u := by
    unfold u
    rw [←pow_add, Nat.add_sub_of_le (by omega : j ≤ k)]
  have even : 2 ∣ u := dvd_pow_self 2 (by omega : k-j ≠ 0)
  have lt : u < M := by
    by_contra! bad
    have above : M+1 ≤ u := by have := Nat.odd_iff.mp odd; omega
    have cap : A*M ≤ (A-1)*(M+1) := by
      rw [mul_add, mul_one, Nat.sub_mul, one_mul]
      omega
    have cut := Nat.mul_le_mul_left (2^j) cap
    have jump := Nat.mul_le_mul_left (A-1) (Nat.mul_le_mul_left (2^j) above)
    rw [←eq] at jump
    have up := Nat.mul_le_mul_left A ceil
    linarith only [cut, jump, up, low]
  rw [eq, ←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

theorem cnn_round {A B M : ℕ} (big : 4*M ≤ A) (small : 2*M ≤ B)
    (odd : Odd M) (pos : 1 < M) (low : (A-1)*2^k < A*F)
    (high : A*F ≤ (A+2)*2^k) (ceil : F ≤ 2^j*M) :
    B*F + 2^j*M ≤ B*(2^j*M) := by
  have left := cnn_binary big odd pos low ceil
  have middle : 2*F + 2^j ≤ 2*(2^j*M) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < A by omega)
    have close := Nat.mul_le_mul_left (A+2) left
    have room := Nat.mul_le_mul_left (2^j) big
    linarith only [close, room, high, show 0 ≤ (2:ℕ)^j from Nat.zero_le _]
  have twice := Nat.mul_le_mul_left B middle
  have extra := Nat.mul_le_mul_left (2^j) small
  linarith only [twice, extra]

#print axioms cnn_binary
#print axioms cnn_round

end FiveSeedForest
