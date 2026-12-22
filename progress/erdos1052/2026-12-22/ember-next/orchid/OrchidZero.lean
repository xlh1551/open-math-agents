import OrchidDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem orchid_fraction (large : 2^177*k^6≤M) :
    k*(orchidExceptions M).card≤M := by
  by_cases kz : k=0
  · simp [kz]
  have step : 2^1236*k^38≤M^7 := by
    apply le_trans _ (Nat.pow_le_pow_left large 7)
    rw [mul_pow,←pow_mul,←pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega : 0<k) (by decide))
  have bound : (k*(orchidExceptions M).card)^38≤M^38 := by
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ (orchid_density M)).trans
    calc
      _ = 2^1236*k^38*M^31 := by ring
      _ ≤ M^7*M^31 := Nat.mul_le_mul_right _ step
      _ = _ := by rw [←pow_add]
  by_contra! no
  exact (Nat.pow_lt_pow_left no (by decide : 38≠0)).not_ge bound

theorem orchid_zero (k : ℕ) : ∃ M₀ : ℕ, ∀ M≥M₀, k*(orchidExceptions M).card≤M :=
  ⟨2^177*k^6,fun _ large => orchid_fraction large⟩

#print axioms orchid_fraction
#print axioms orchid_zero

end FiveSeedForest
