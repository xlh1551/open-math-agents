import Oleander53High

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

/-- Unresolved vectors after the prefix and short continuation tests.
Order is inherited from the two tables of masks. -/
def olxRemaining (b : Bool) : List ChvVector :=
  if b then [(0,5,1,3,3), (1,3,2,2,4), (1,3,3,2,3)]
  else [(0,4,2,3,3), (0,4,3,3,2), (1,2,2,4,3), (1,2,5,2,2), (1,5,3,1,2)]

variable {b : Bool} {n : ℕ} {S : Finset ℕ} {h : ChvVector} {M : List (List ℕ)}

theorem olx_low (hit : (h,M) ∈ mmxLowGroups) (fail : olvCheck true h M = false)
    (one : h ≠ (0,2,2,4,4)) (three : h ≠ (0,2,5,2,3)) :
    h ∈ olxRemaining true := by
  have casesLeft : ∀ z ∈ mmxLowGroups,
      z.1 ≠ (0,2,2,4,4) → z.1 ≠ (0,2,5,2,3) →
      z.1 ≠ (0,2,4,2,4) → z.1 ≠ (0,3,1,2,6) → z.1 ≠ (1,2,3,4,2) →
      z.1 ≠ (1,2,6,2,1) → z.1 ≠ (1,5,2,3,1) → z.1 ≠ (2,4,2,2,2) →
      z.1 ∈ olxRemaining true := by decide +kernel
  have reject : olvCheck true h M ≠ true := by rw [fail]; decide
  exact casesLeft (h,M) hit one three
    (fun e => reject (olx_g02 (h,M) hit e)) (fun e => reject (olx_g04 (h,M) hit e))
    (fun e => reject (olx_g06 (h,M) hit e)) (fun e => reject (olx_g07 (h,M) hit e))
    (fun e => reject (olx_g10 (h,M) hit e)) (fun e => reject (olx_g11 (h,M) hit e))

theorem olx_high (hit : (h,M) ∈ mmxHighGroups) (fail : olvCheck false h M = false) :
    h ∈ olxRemaining false := by
  have casesLeft : ∀ z ∈ mmxHighGroups,
      z.1 ≠ (0,5,2,1,4) → z.1 ≠ (0,7,1,2,2) → z.1 ≠ (0,7,2,2,1) →
      z.1 ≠ (1,2,3,4,2) → z.1 ≠ (1,3,2,2,4) → z.1 ≠ (2,1,2,3,4) →
      z.1 ∈ olxRemaining false := by decide +kernel
  have reject : olvCheck false h M ≠ true := by rw [fail]; decide
  exact casesLeft (h,M) hit
    (fun e => reject (olx_g14 (h,M) hit e)) (fun e => reject (olx_g15 (h,M) hit e))
    (fun e => reject (olx_g16 (h,M) hit e)) (fun e => reject (olx_g18 (h,M) hit e))
    (fun e => reject (olx_g20 (h,M) hit e)) (fun e => reject (olx_g22 (h,M) hit e))

/-- The transfer to stronger searches is preserved for the three low and
five high vectors which remain after fourteen group eliminations. -/
theorem olx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    h ∈ olxRemaining b ∧ ∃ M, (h,M) ∈ mmxGroups b ∧ ∀ finish : NglFinish,
      nglCheck (olvWrap b h finish) b h M = true → olvReached finish b n S 22000 := by
  intro h
  obtain ⟨M, hit, fail, transfer⟩ := olv_complete D large shape cost ha
  refine ⟨?_, M, hit, transfer⟩
  cases b with
  | false => exact olx_high hit fail
  | true =>
    obtain ⟨one, three⟩ := ngl_complete D large shape cost (ha.mp rfl)
    exact olx_low hit fail one three

#print axioms olx_low
#print axioms olx_high
#print axioms olx_complete

end FiveSeedForest
