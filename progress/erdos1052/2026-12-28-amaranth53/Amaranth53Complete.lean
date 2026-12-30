import Amaranth53Checks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

theorem amr_roots (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ((crdOutside n S \ S).filter (yrrRoot n S)).card ≤ 18 :=
  aly_roots aln35cert aln44cert amr_checks D large cost at60

theorem amr_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 18 :=
  aly_complete aln35cert aln44cert amr_checks D large cost at60

theorem amr_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 18 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S :=
  aly_raise aln35cert aln44cert amr_checks D large cost many

#print axioms amr_roots
#print axioms amr_complete
#print axioms amr_raise

end FiveSeedForest
