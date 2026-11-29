import FiveSieveStates
import FivePeriodBlock4
namespace FiveLeafProduct

theorem foldBlock4_checked :
    ((periodBlock4.map Prod.fst).foldl sieveStep sieveState4)=sieveState5 := by
  decide +kernel

end FiveLeafProduct
