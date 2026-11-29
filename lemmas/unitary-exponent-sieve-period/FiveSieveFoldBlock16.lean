import FiveSieveStates
import FivePeriodBlock16
namespace FiveLeafProduct

theorem foldBlock16_checked :
    ((periodBlock16.map Prod.fst).foldl sieveStep sieveState16)=sieveState17 := by
  decide +kernel

end FiveLeafProduct
