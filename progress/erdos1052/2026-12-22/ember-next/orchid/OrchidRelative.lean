import OrchidPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem orchid_logarithm (pos : 0<M) : (Nat.log 2 M+1)^38≤2^228*M := by
  let t := Nat.log 2 M
  let b := t/38
  have up : t+1≤64*2^b := by
    have := Nat.lt_two_pow_self (n:=b)
    have : t<38*(b+1) := by unfold b;omega
    omega
  apply (Nat.pow_le_pow_left up 38).trans
  rw [mul_pow,←pow_mul,show (64:ℕ)^38=2^228 by decide]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0<2)
    (show b*38≤t by unfold b;omega)).trans (Nat.pow_log_le_self 2 pos.ne'))

theorem orchid_relative (large : 2^251*k^7≤M) :
    k*(orchidExceptions M).card≤(orchidPrimes M).card := by
  by_cases kz : k=0
  · simp [kz]
  have ge : 8≤M := by
    have := Nat.mul_le_mul_left (2^251) (show 1≤k^7 by exact (by positivity : 0<k^7))
    omega
  have step : 2^1502*k^38≤M^6 := by
    apply le_trans _ (Nat.pow_le_pow_left large 6)
    rw [mul_pow,←pow_mul,←pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega : 0<k) (by decide))
  let P := (orchidExceptions M).card
  let L := Nat.log 2 M+1
  have bound : (2*L*(k*P))^38≤M^38 := by
    rw [mul_pow,mul_pow,mul_pow]
    calc
      _ ≤ (2^38*(2^228*M))*(k^38*(2^1236*M^31)) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (orchid_logarithm (by omega)))
        (Nat.mul_le_mul_left _ (orchid_density M))
      _ = 2^1502*k^38*M^32 := by ring
      _ ≤ M^6*M^32 := Nat.mul_le_mul_right _ step
      _ = _ := by rw [←pow_add]
  have small : 2*L*(k*P)≤M := by
    by_contra! no
    exact (Nat.pow_lt_pow_left no (by decide : 38≠0)).not_ge bound
  exact (lt_of_mul_lt_mul_left (small.trans_lt (orchid_prime_lower ge)) (Nat.zero_le _)).le

theorem orchid_relative_zero (k : ℕ) :
    ∃ M₀ : ℕ, ∀ M≥M₀, k*(orchidExceptions M).card≤(orchidPrimes M).card :=
  ⟨2^251*k^7,fun _ large => orchid_relative large⟩

#print axioms orchid_logarithm
#print axioms orchid_relative
#print axioms orchid_relative_zero

end FiveSeedForest
