import FiveSieveStates
import FivePeriodBlock10
namespace FiveLeafProduct

theorem foldBlock10_checked :
    ((periodBlock10.map Prod.fst).foldl sieveStep sieveState10)=sieveState11 := by
  decide +kernel

end FiveLeafProduct
