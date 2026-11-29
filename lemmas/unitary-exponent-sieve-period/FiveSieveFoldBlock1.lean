import FiveSieveStates
import FivePeriodBlock1
namespace FiveLeafProduct

theorem foldBlock1_checked :
    ((periodBlock1.map Prod.fst).foldl sieveStep sieveState1)=sieveState2 := by
  decide +kernel

end FiveLeafProduct
