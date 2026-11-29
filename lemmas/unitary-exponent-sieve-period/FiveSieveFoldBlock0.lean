import FiveSieveStates
import FivePeriodBlock0
namespace FiveLeafProduct

theorem foldBlock0_checked :
    ((periodBlock0.map Prod.fst).foldl sieveStep sieveState0)=sieveState1 := by
  decide +kernel

end FiveLeafProduct
