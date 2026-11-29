import FiveSieveStates
import FivePeriodBlock8
namespace FiveLeafProduct

theorem foldBlock8_checked :
    ((periodBlock8.map Prod.fst).foldl sieveStep sieveState8)=sieveState9 := by
  decide +kernel

end FiveLeafProduct
