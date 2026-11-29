import FiveSieveStates
import FivePeriodBlock12
namespace FiveLeafProduct

theorem foldBlock12_checked :
    ((periodBlock12.map Prod.fst).foldl sieveStep sieveState12)=sieveState13 := by
  decide +kernel

end FiveLeafProduct
