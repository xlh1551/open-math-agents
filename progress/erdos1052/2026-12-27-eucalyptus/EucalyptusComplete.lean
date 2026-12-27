import EucalyptusBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S : Finset ℕ}

theorem euc_cap (D : Data n S) (cost : oddCost S (sourceForest n S 2) ≤ 22) :
    padicValNat 2 n + 1 - charge (sourceForest n S 2) 2 ≤ 139 := by
  let m := padicValNat 2 n + 1 - charge (sourceForest n S 2) 2
  have hi := (crs_limits D (sourceForest n S 2)).2.trans
    (Nat.pow_le_pow_right (by decide : 0 < 79) cost)
  have bound : 2^m < 2^140 := (crs_price D).2.trans_le
    ((Nat.mul_le_mul_left 2 hi).trans (by decide : 2*79^22 ≤ 2^140))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp bound)

/-- Nine outside ordinary primes remain even at the higher cutoff. -/
theorem euc_nine (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 22) :
    9 ≤ (eucBig n S 40).card := by
  let m := padicValNat 2 n + 1 - charge (sourceForest n S 2) 2
  let P := eucBig n S 40
  have cap : m ≤ 139 := euc_cap D cost
  change 9 ≤ P.card
  by_contra! bad
  have bound : 1441792 < (4+m+40*(m-(5+P.card))) * 2^P.card :=
    euc_bound D large shape (h := 40) (by change P.card ≤ 11; omega)
  have first : 4+m+40*(m-(5+P.card)) ≤ 5503 := by omega
  have second : 2^P.card ≤ 2^8 := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact bound.not_ge ((Nat.mul_le_mul first second).trans (by decide))

/-- A tenth prime is needed above 2^21. The count does not distinguish
the three alternatives for the exponent at 11. -/
theorem euc_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 22) :
    10 ≤ (eucBig n S 21).card := by
  let m := padicValNat 2 n + 1 - charge (sourceForest n S 2) 2
  let P := eucBig n S 21
  have cap : m ≤ 139 := euc_cap D cost
  have sub : eucBig n S 40 ⊆ P := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1, (by decide : 2^21 ≤ 2^40).trans (mem_filter.mp h).2⟩
  have nine : 9 ≤ P.card := (euc_nine D large shape cost).trans (card_le_card sub)
  change 10 ≤ P.card
  by_contra! bad
  have bound : 1441792 < (4+m+21*(m-(5+P.card))) * 2^P.card :=
    euc_bound D large shape (h := 21) (by change P.card ≤ 11; omega)
  have first : 4+m+21*(m-(5+P.card)) ≤ 2768 := by omega
  have second : 2^P.card ≤ 2^9 := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact bound.not_ge ((Nat.mul_le_mul first second).trans (by decide))

#print axioms euc_cap
#print axioms euc_nine
#print axioms euc_complete

end FiveSeedForest
