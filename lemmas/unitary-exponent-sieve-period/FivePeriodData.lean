import FivePeriodBlock0
import FivePeriodBlock1
import FivePeriodBlock2
import FivePeriodBlock3
import FivePeriodBlock4
import FivePeriodBlock5
import FivePeriodBlock6
import FivePeriodBlock7
import FivePeriodBlock8
import FivePeriodBlock9
import FivePeriodBlock10
import FivePeriodBlock11
import FivePeriodBlock12
import FivePeriodBlock13
import FivePeriodBlock14
import FivePeriodBlock15
import FivePeriodBlock16
import FivePeriodBlock17
import FivePeriodBlock18
import FivePeriodBlock19
import FivePeriodBlock20
import FivePeriodBlock21
import FivePeriodBlock22
import FivePeriodBlock23
import FivePeriodBlock24
namespace FiveLeafProduct
def periodRows : List (ℕ×ℕ) :=
  periodBlock0 ++ periodBlock1 ++ periodBlock2 ++ periodBlock3 ++ periodBlock4 ++ periodBlock5 ++ periodBlock6 ++ periodBlock7 ++ periodBlock8 ++ periodBlock9 ++ periodBlock10 ++ periodBlock11 ++ periodBlock12 ++ periodBlock13 ++ periodBlock14 ++ periodBlock15 ++ periodBlock16 ++ periodBlock17 ++ periodBlock18 ++ periodBlock19 ++ periodBlock20 ++ periodBlock21 ++ periodBlock22 ++ periodBlock23 ++ periodBlock24
private theorem combineRows {X Y : List (ℕ×ℕ)} (x : X.all periodValid=true) (y : Y.all periodValid=true) :
    (X++Y).all periodValid=true := by rw [List.all_append,x,y];rfl

set_option maxHeartbeats 1200000 in
theorem periodRows_correct : periodRows.all periodValid=true :=
  combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (periodBlock0_correct) periodBlock1_correct) periodBlock2_correct) periodBlock3_correct) periodBlock4_correct) periodBlock5_correct) periodBlock6_correct) periodBlock7_correct) periodBlock8_correct) periodBlock9_correct) periodBlock10_correct) periodBlock11_correct) periodBlock12_correct) periodBlock13_correct) periodBlock14_correct) periodBlock15_correct) periodBlock16_correct) periodBlock17_correct) periodBlock18_correct) periodBlock19_correct) periodBlock20_correct) periodBlock21_correct) periodBlock22_correct) periodBlock23_correct) periodBlock24_correct

def forbiddenOddPrimes : List ℕ := 3::periodRows.map Prod.fst


end FiveLeafProduct
