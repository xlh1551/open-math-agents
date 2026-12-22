import AnisePrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_empty (N : ℕ) : zephyrSmall N 0=∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
  obtain ⟨_,g,cap,hit⟩ := mem_filter.mp he
  have := (zephyr_witness_gap hit).1
  omega

theorem anise_ratio (pos : 0<N) (small : 1843500*(k+1)*Z ≤ Nat.log 2 N) :
    k*(zephyrSmall N Z).card ≤ anisePi N := by
  by_cases z : Z=0
  · rw [z,anise_empty,card_empty,mul_zero]
    exact Nat.zero_le _
  have zp := Nat.pos_of_ne_zero z
  rw [show 1843500*(k+1)*Z=k*(1843500*Z)+1843500*Z by ring] at small
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<1843500*Z)
  calc
    _ = k*(1843500*Z)*(zephyrSmall N Z).card := by ring
    _ ≤ Nat.log 2 N*(zephyrSmall N Z).card := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := anise_log pos zp (by omega)

theorem anise_zero (Z : ℕ → ℕ)
    (small : ∀ c : ℕ,∃ B,∀ N≥B,c*Z N≤Nat.log 2 N) (k : ℕ) :
    ∃ B,∀ N≥B,k*(zephyrSmall N (Z N)).card≤Nat.count Nat.Prime (N+1) := by
  obtain ⟨B,le⟩ := small (1843500*(k+1))
  exact ⟨max B 2,fun N h => anise_ratio (by omega) (le N (by omega))⟩

theorem anise_prime_zero (Z : ℕ → ℕ)
    (small : ∀ c : ℕ,∃ B,∀ N≥B,c*Z N≤Nat.log 2 N) (k : ℕ) :
    ∃ B,∀ N≥B,k*((zephyrSmall N (Z N)).filter Nat.Prime).card≤Nat.count Nat.Prime (N+1) := by
  obtain ⟨B,le⟩ := anise_zero Z small k
  exact ⟨B,fun N h => (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (le N h)⟩

#print axioms anise_empty
#print axioms anise_ratio
#print axioms anise_zero
#print axioms anise_prime_zero

end FiveSeedForest
