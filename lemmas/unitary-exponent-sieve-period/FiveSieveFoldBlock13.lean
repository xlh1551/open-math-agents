import FiveSieveStates
import FivePeriodBlock13
namespace FiveLeafProduct

theorem foldBlock13_checked :
    ((periodBlock13.map Prod.fst).foldl sieveStep sieveState13)=sieveState14 := by
  decide +kernel

end FiveLeafProduct
