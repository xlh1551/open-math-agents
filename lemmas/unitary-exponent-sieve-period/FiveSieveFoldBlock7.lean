import FiveSieveStates
import FivePeriodBlock7
namespace FiveLeafProduct

theorem foldBlock7_checked :
    ((periodBlock7.map Prod.fst).foldl sieveStep sieveState7)=sieveState8 := by
  decide +kernel

end FiveLeafProduct
