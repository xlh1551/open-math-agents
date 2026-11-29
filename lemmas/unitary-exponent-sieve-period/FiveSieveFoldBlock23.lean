import FiveSieveStates
import FivePeriodBlock23
namespace FiveLeafProduct

theorem foldBlock23_checked :
    ((periodBlock23.map Prod.fst).foldl sieveStep sieveState23)=sieveState24 := by
  decide +kernel

end FiveLeafProduct
