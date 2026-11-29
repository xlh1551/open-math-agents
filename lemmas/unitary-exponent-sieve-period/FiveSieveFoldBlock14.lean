import FiveSieveStates
import FivePeriodBlock14
namespace FiveLeafProduct

theorem foldBlock14_checked :
    ((periodBlock14.map Prod.fst).foldl sieveStep sieveState14)=sieveState15 := by
  decide +kernel

end FiveLeafProduct
