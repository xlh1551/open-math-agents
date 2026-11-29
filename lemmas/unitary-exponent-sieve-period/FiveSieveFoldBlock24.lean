import FiveSieveStates
import FivePeriodBlock24
namespace FiveLeafProduct

theorem foldBlock24_checked :
    ((periodBlock24.map Prod.fst).foldl sieveStep sieveState24)=sieveState25 := by
  decide +kernel

end FiveLeafProduct
