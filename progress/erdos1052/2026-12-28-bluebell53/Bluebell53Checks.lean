import Bluebell53Minor15

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem blb_cover : blbCover := by
  refine blb_route blbOrdinaryTest ?_ ?_
  · intro s bound
    interval_cases s
    · exact blbMajor00
    · exact blbMajor01
    · exact blbMajor02
    · exact blbMajor03
    · exact blbMajor04
    · exact blbMajor05
    · exact blbMajor06
    · exact blbMajor07
  · intro s bound
    interval_cases s
    · exact blbMinor00
    · exact blbMinor01
    · exact blbMinor02
    · exact blbMinor03
    · exact blbMinor04
    · exact blbMinor05
    · exact blbMinor06
    · exact blbMinor07
    · exact blbMinor08
    · exact blbMinor09
    · exact blbMinor10
    · exact blbMinor11
    · exact blbMinor12
    · exact blbMinor13
    · exact blbMinor14
    · exact blbMinor15

#print axioms blb_cover

theorem blb_room {n : ℕ} {S : Finset ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (high : 11 ≤ (angHigh n S).card) :
    (angHigh n S ∪ adoRoots n S).card ≤ 19 :=
  blb_bound D large cost at60 high blb_cover

#print axioms blb_room

end FiveSeedForest
