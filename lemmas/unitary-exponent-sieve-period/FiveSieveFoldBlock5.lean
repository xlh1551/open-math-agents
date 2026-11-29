import FiveSieveStates
import FivePeriodBlock5
namespace FiveLeafProduct

theorem foldBlock5_checked :
    ((periodBlock5.map Prod.fst).foldl sieveStep sieveState5)=sieveState6 := by
  decide +kernel

end FiveLeafProduct
