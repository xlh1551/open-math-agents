import FiveSieveStates
import FivePeriodBlock22
namespace FiveLeafProduct

theorem foldBlock22_checked :
    ((periodBlock22.map Prod.fst).foldl sieveStep sieveState22)=sieveState23 := by
  decide +kernel

end FiveLeafProduct
