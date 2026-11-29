import FiveSieveStates
import FivePeriodBlock18
namespace FiveLeafProduct

theorem foldBlock18_checked :
    ((periodBlock18.map Prod.fst).foldl sieveStep sieveState18)=sieveState19 := by
  decide +kernel

end FiveLeafProduct
