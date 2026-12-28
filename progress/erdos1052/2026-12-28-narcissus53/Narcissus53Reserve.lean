import Myrtle53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n L : ℕ} {S O : Finset ℕ} {b : Bool}

/-- Every recorded group has dyadic index at most 66. -/
theorem nrx_bits (b : Bool) : ∀ z ∈ mmxGroups b, fmtBits z.1 ≤ 66 := by
  cases b <;> decide +kernel

theorem nrx_cap (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) : kdnM n S ≤ 66 := by
  obtain ⟨M, hit, _⟩ := mnx_complete D large shape cost ha
  rw [←(mlw_index D shape).2.1]
  exact nrx_bits b (chvVector (sourceForest n S 2) 53,M) hit

/-- Eleven ordinary primes are forced above the graph cutoff by the
smaller denominator bound available after classification. -/
theorem nrx_reserve (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    10 < ((kdnOutside n S b).filter fun q => 2^28 ≤ q).card :=
  kdn_reserve (t := 28) (k := 10) D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
    (nrx_cap D large shape cost ha) (by decide) (by unfold kdnFits; decide +kernel)

def nrxPrefix (O : Finset ℕ) (L : ℕ) : Finset ℕ := O.filter fun p => p < L

theorem nrx_large (small : L ≤ 58000)
    (many : 10 < (O.filter fun q => 2^28 ≤ q).card) :
    10 < ((O \ nrxPrefix O L).filter fun q => 2^28 ≤ q).card := by
  apply many.trans_le
  apply card_le_card
  intro p pm
  obtain ⟨member, hi⟩ := mem_filter.mp pm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨member, fun m =>
    (mem_filter.mp m).2.not_ge (small.trans ((by decide : 58000 ≤ 2^28).trans hi))⟩, hi⟩

theorem nrx_lower (O : Finset ℕ) (L : ℕ) :
    ∀ p ∈ O \ nrxPrefix O L, L ≤ p := by
  intro p pm
  obtain ⟨member, miss⟩ := mem_sdiff.mp pm
  exact le_of_not_gt fun lt => miss (mem_filter.mpr ⟨member, lt⟩)

#print axioms nrx_bits
#print axioms nrx_cap
#print axioms nrx_reserve
#print axioms nrx_large
#print axioms nrx_lower

end FiveSeedForest
