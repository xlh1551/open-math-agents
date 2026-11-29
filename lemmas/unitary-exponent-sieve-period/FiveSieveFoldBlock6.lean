import FiveSieveStates
import FivePeriodBlock6
namespace FiveLeafProduct

theorem foldBlock6_checked :
    ((periodBlock6.map Prod.fst).foldl sieveStep sieveState6)=sieveState7 := by
  decide +kernel

end FiveLeafProduct
