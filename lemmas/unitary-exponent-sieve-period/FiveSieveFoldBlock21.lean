import FiveSieveStates
import FivePeriodBlock21
namespace FiveLeafProduct

theorem foldBlock21_checked :
    ((periodBlock21.map Prod.fst).foldl sieveStep sieveState21)=sieveState22 := by
  decide +kernel

end FiveLeafProduct
