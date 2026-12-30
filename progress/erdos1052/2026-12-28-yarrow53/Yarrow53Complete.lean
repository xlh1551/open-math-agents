import Yarrow53Parent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S : Finset ℕ}

/-- At index sixty an ordinary outside prime either has a larger
ordinary parent or lies in a sparse progression determined by the
repeated base that supplies it. -/
theorem yrr_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    4096 ∣ n.factorization 11 ∧
    (∀ s ∈ S, 2^yrrLevel s ∣ n.factorization s) ∧
    ∀ q ∈ crdOutside n S \ S,
      (yrrRoot n S q ∧ 3072 ∣ q-1 ∧ (24576 ∣ q-1 ∨ q ∣ crdPower n 17+1)) ∨
      ∃ p ∈ crdOutside n S \ S, q < p ∧ q ∣ p+1 := by
  have shape := (scl_equality D large cost).1
  have four := ((trx_complete D large cost).2 at60).1
  refine ⟨yrr_eleven D four, fun _ sm => yrr_level D large shape four sm, ?_⟩
  intro q qm
  exact (yrr_parent D qm).imp_left (fun h => ⟨h, yrr_root D large shape four qm h⟩)

theorem yrr_max (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (qm : q ∈ crdOutside n S \ S) (top : ∀ p ∈ crdOutside n S \ S, p ≤ q) :
    yrrRoot n S q ∧ 3072 ∣ q-1 ∧ (24576 ∣ q-1 ∨ q ∣ crdPower n 17+1) := by
  apply ((yrr_complete D large cost at60).2.2 q qm).resolve_right
  rintro ⟨p, pm, gt, _⟩
  exact gt.not_ge (top p pm)

#print axioms yrr_complete
#print axioms yrr_max

end FiveSeedForest
