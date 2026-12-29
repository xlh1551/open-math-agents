import Veronica53Bases

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- At index sixty and binary odd cost thirteen, the binary exponent is a
first, second or third power of a prime at least 163 and congruent to one
modulo six. The third power requires 13567 to be selected. -/
theorem vrc_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ∃ p k : ℕ, p.Prime ∧ 163 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ k ≤ 3 ∧
      (k = 3 → 13567 ∈ lotChosen n S) ∧ p^k = padicValNat 2 n := by
  obtain ⟨p, k, pr, low, res, pos, top, required, eq⟩ := vrb_complete D large cost at60
  have div : p ∣ padicValNat 2 n := eq ▸ dvd_pow_self p pos.ne'
  exact ⟨p, k, pr, vrc_base_lower D pr div low res, res, pos, top, required, eq⟩

#print axioms vrc_complete

end FiveSeedForest
