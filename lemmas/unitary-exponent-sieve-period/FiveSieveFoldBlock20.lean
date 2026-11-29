import FiveSieveStates
import FivePeriodBlock20
namespace FiveLeafProduct

theorem foldBlock20_checked :
    ((periodBlock20.map Prod.fst).foldl sieveStep sieveState20)=sieveState21 := by
  decide +kernel

end FiveLeafProduct
