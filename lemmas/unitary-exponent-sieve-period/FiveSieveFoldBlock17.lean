import FiveSieveStates
import FivePeriodBlock17
namespace FiveLeafProduct

theorem foldBlock17_checked :
    ((periodBlock17.map Prod.fst).foldl sieveStep sieveState17)=sieveState18 := by
  decide +kernel

end FiveLeafProduct
