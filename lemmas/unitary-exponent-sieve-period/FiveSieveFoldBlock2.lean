import FiveSieveStates
import FivePeriodBlock2
namespace FiveLeafProduct

theorem foldBlock2_checked :
    ((periodBlock2.map Prod.fst).foldl sieveStep sieveState2)=sieveState3 := by
  decide +kernel

end FiveLeafProduct
