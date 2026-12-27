import CornflowerEntry

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s i j : ℕ} {S L : Finset ℕ}

theorem cfz_pos (D : Data n S) (sm : s ∈ S) (i : ℕ) : 0 < cfzFactor s i :=
  cft_pos (cfz_table D sm) i

theorem cfz_anti (D : Data n S) (sm : s ∈ S) (le : i ≤ j) :
    cfzFactor s j ≤ cfzFactor s i :=
  cft_anti (cfz_table D sm) le

theorem cfz_product (D : Data n S) (sm : s ∈ S) (sub : L ⊆ cedPaid n S)
    (labels : ∀ q ∈ L, s ∣ q+1) :
    cfzFactor s L.card ≤ ∏ q ∈ L, cfzA q :=
  cft_product (cfz_table D sm) (fun q h => cfz_entry D sm (sub h) (labels q h))

theorem cfz_group (D : Data n S) (sm : s ∈ S) :
    cfzFactor s (charge (sourceForest n S 2) s) ≤ ∏ q ∈ ctrGroup n S s, cfzA q :=
  (cfz_anti D sm (ctr_count D sm)).trans
    (cfz_product D sm (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))

#print axioms cfz_pos
#print axioms cfz_anti
#print axioms cfz_product
#print axioms cfz_group

end FiveSeedForest
