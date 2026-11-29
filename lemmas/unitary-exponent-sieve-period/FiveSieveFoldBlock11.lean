import FiveSieveStates
import FivePeriodBlock11
namespace FiveLeafProduct

theorem foldBlock11_checked :
    ((periodBlock11.map Prod.fst).foldl sieveStep sieveState11)=sieveState12 := by
  decide +kernel

end FiveLeafProduct
