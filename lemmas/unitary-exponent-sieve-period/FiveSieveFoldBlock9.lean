import FiveSieveStates
import FivePeriodBlock9
namespace FiveLeafProduct

theorem foldBlock9_checked :
    ((periodBlock9.map Prod.fst).foldl sieveStep sieveState9)=sieveState10 := by
  decide +kernel

end FiveLeafProduct
