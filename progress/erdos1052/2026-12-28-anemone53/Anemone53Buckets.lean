import Anemone53Route

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Each threshold belongs to the interval on its right.
The first and final intervals extend to the ends of the natural numbers. -/
def aemBucket (u : ℕ) : ℕ :=
  if u < 7012332470893195154250024797569032221405152515827520673561 then
    if u < 5179220999384553601508655751000410505694411938636033376629 then
      if u < 3593507126184979564825653721304823181040115450460446590191 then 0 else 1
    else
      if u < 5617416647593165704831359399279279146073366027485579752259 then 2 else 3
  else
    if u < 64463109192552378248403370946932242315588165334894249339014793 then
      if u < 8944513555231355383433241424577805233188312104189572545999 then 4 else 5
    else
      6

theorem aem_bucket (u : ℕ) : aemBucket u < 7 := by
  unfold aemBucket
  split_ifs <;> decide

#print axioms aem_bucket

end FiveSeedForest
