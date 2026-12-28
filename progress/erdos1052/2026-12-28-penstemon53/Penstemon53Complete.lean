import Penstemon53Root

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ}

/-- The last low row cannot arise at binary cost twelve. -/
theorem pst_low (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    n.factorization 11 ≠ 2 := by
  intro low
  have ha : true = true ↔ n.factorization 11 = 2 := by simp [low]
  exact pnx_complete D large shape cost ha (ppv_complete D large shape cost ha).2 psf08_t00193

/-- Only high group 13 remains. The high branch and the transfer to an
arbitrary continuation follow with no additional condition on 11. -/
theorem pst_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    4 ∣ n.factorization 11 ∧ chvVector (sourceForest n S 2) 53 = (0,4,3,3,2) ∧
    ∀ finish : NglFinish,
      nglCheck (olvWrap false (ppvVector false) finish) false (ppvVector false) (ppvMasks false) =
        true → olvReached finish false n S 22000 := by
  have low := pst_low D large shape cost
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [low]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have mult : 4 ∣ n.factorization 11 := by
    by_contra bad
    exact Bool.false_ne_true (hb.mpr bad)
  exact ⟨mult, ppv_complete D large shape cost ha⟩

/-- The single outstanding Boolean decision suffices to exclude cost
twelve under these hypotheses. -/
theorem pst_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    pnxPiece false (ppvVector false) (ppvMasks false) [] ≠ true := by
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  exact pnx_complete D large shape cost ha (pst_complete D large shape cost).2.2

#print axioms pst_low
#print axioms pst_complete
#print axioms pst_pending

end FiveSeedForest
