import Anemone53Other06

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem aem_other (u : ℕ) : aemOther aemBucket (aemBucket u) = true := by
  have bound := aem_bucket u
  generalize aemBucket u = s at bound ⊢
  interval_cases s
  · exact aemOther00
  · exact aemOther01
  · exact aemOther02
  · exact aemOther03
  · exact aemOther04
  · exact aemOther05
  · exact aemOther06

#print axioms aem_other

theorem aem_cover : anxCover 18 (2^107) 5 13 := by
  refine aem_route aemBucket aem_other ?_ ?_ ?_
  · intro s
    cases s
    · exact aemOrdinary0
    · exact aemOrdinary1
  · intro s bound
    interval_cases s
    · exact aemMajor0
    · exact aemMajor1
    · exact aemMajor2
    · exact aemMajor3
    · exact aemMajor4
    · exact aemMajor5
  · intro s bound
    interval_cases s
    · exact aemMinor0
    · exact aemMinor1
    · exact aemMinor2

#print axioms aem_cover

end FiveSeedForest
