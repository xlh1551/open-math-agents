import FiveOddUniversalPart0
import FiveOddUniversalPart1500
import FiveOddUniversalPart3000
import FiveOddUniversalPart4500
import FiveOddUniversalPart6000
import FiveOddUniversalPart7500
import FiveOddUniversalPart9000
import FiveOddUniversalPart10500
import FiveOddUniversalPart12000
import FiveOddUniversalPart13500
import FiveOddUniversalPart15000
import FiveOddUniversalPart16500
import FiveOddUniversalPart18000
import FiveOddUniversalPart19500
import FiveOddUniversalPart21000
namespace FiveNoFive
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
theorem odd_table : TightSpan oddSet oddKeep false 5 0 21846 := (tight_splice (tight_splice (tight_splice oddBlock0 (tight_splice oddBlock1500 oddBlock3000)) (tight_splice (tight_splice oddBlock4500 oddBlock6000) (tight_splice oddBlock7500 oddBlock9000))) (tight_splice (tight_splice (tight_splice oddBlock10500 oddBlock12000) (tight_splice oddBlock13500 oddBlock15000)) (tight_splice (tight_splice oddBlock16500 oddBlock18000) (tight_splice oddBlock19500 oddBlock21000))))
theorem odd_cover {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=oddSet.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n)  :
    small (ordinary n S) 131071⊆oddKeep.toFinset :=
  low_tight D big (flag:=false) (fun h => by contradiction) D.noFive h13 (by decide) shape (by decide +kernel) odd_table
end FiveNoFive
