import FiveSieveStates
import FivePeriodBlock19
namespace FiveLeafProduct

theorem foldBlock19_checked :
    ((periodBlock19.map Prod.fst).foldl sieveStep sieveState19)=sieveState20 := by
  decide +kernel

end FiveLeafProduct
