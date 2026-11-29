import FiveSieveStates
import FivePeriodBlock3
namespace FiveLeafProduct

theorem foldBlock3_checked :
    ((periodBlock3.map Prod.fst).foldl sieveStep sieveState3)=sieveState4 := by
  decide +kernel

end FiveLeafProduct
