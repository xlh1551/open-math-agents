import FiveSieveStates
import FivePeriodBlock15
namespace FiveLeafProduct

theorem foldBlock15_checked :
    ((periodBlock15.map Prod.fst).foldl sieveStep sieveState15)=sieveState16 := by
  decide +kernel

end FiveLeafProduct
