import FiveUniqueUniversalPart0
import FiveUniqueUniversalPart1500
import FiveUniqueUniversalPart3000
import FiveUniqueUniversalPart4500
import FiveUniqueUniversalPart6000
import FiveUniqueUniversalPart7500
import FiveUniqueUniversalPart9000
import FiveUniqueUniversalPart10500
import FiveUniqueUniversalPart12000
import FiveUniqueUniversalPart13500
import FiveUniqueUniversalPart15000
import FiveUniqueUniversalPart16500
import FiveUniqueUniversalPart18000
import FiveUniqueUniversalPart19500
import FiveUniqueUniversalPart21000
import FiveUniqueUniversalPart22500
import FiveUniqueUniversalPart24000
import FiveUniqueUniversalPart25500
import FiveUniqueUniversalPart27000
import FiveUniqueUniversalPart28500
import FiveUniqueUniversalPart30000
import FiveUniqueUniversalPart31500
import FiveUniqueUniversalPart33000
import FiveUniqueUniversalPart34500
import FiveUniqueUniversalPart36000
import FiveUniqueUniversalPart37500
import FiveUniqueUniversalPart39000
import FiveUniqueUniversalPart40500
import FiveUniqueUniversalPart42000
import FiveUniqueUniversalPart43500
import FiveUniqueUniversalPart45000
import FiveUniqueUniversalPart46500
import FiveUniqueUniversalPart48000
import FiveUniqueUniversalPart49500
import FiveUniqueUniversalPart51000
import FiveUniqueUniversalPart52500
import FiveUniqueUniversalPart54000
import FiveUniqueUniversalPart55500
import FiveUniqueUniversalPart57000
import FiveUniqueUniversalPart58500
import FiveUniqueUniversalPart60000
import FiveUniqueUniversalPart61500
import FiveUniqueUniversalPart63000
import FiveUniqueUniversalPart64500
import FiveUniqueUniversalPart66000
import FiveUniqueUniversalPart67500
import FiveUniqueUniversalPart69000
import FiveUniqueUniversalPart70500
import FiveUniqueUniversalPart72000
import FiveUniqueUniversalPart73500
import FiveUniqueUniversalPart75000
import FiveUniqueUniversalPart76500
import FiveUniqueUniversalPart78000
import FiveUniqueUniversalPart79500
import FiveUniqueUniversalPart81000
import FiveUniqueUniversalPart82500
import FiveUniqueUniversalPart84000
import FiveUniqueUniversalPart85500
import FiveUniqueUniversalPart87000
namespace FiveNoFive
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
theorem universal_table : TightSpan uniqueSet uniqueKeep true 5 0 87382 := (tight_splice (tight_splice (tight_splice (tight_splice (tight_splice universalBlock0 (tight_splice universalBlock1500 universalBlock3000)) (tight_splice (tight_splice universalBlock4500 universalBlock6000) (tight_splice universalBlock7500 universalBlock9000))) (tight_splice (tight_splice universalBlock10500 (tight_splice universalBlock12000 universalBlock13500)) (tight_splice (tight_splice universalBlock15000 universalBlock16500) (tight_splice universalBlock18000 universalBlock19500)))) (tight_splice (tight_splice (tight_splice universalBlock21000 (tight_splice universalBlock22500 universalBlock24000)) (tight_splice (tight_splice universalBlock25500 universalBlock27000) (tight_splice universalBlock28500 universalBlock30000))) (tight_splice (tight_splice (tight_splice universalBlock31500 universalBlock33000) (tight_splice universalBlock34500 universalBlock36000)) (tight_splice (tight_splice universalBlock37500 universalBlock39000) (tight_splice universalBlock40500 universalBlock42000))))) (tight_splice (tight_splice (tight_splice (tight_splice universalBlock43500 (tight_splice universalBlock45000 universalBlock46500)) (tight_splice (tight_splice universalBlock48000 universalBlock49500) (tight_splice universalBlock51000 universalBlock52500))) (tight_splice (tight_splice (tight_splice universalBlock54000 universalBlock55500) (tight_splice universalBlock57000 universalBlock58500)) (tight_splice (tight_splice universalBlock60000 universalBlock61500) (tight_splice universalBlock63000 universalBlock64500)))) (tight_splice (tight_splice (tight_splice universalBlock66000 (tight_splice universalBlock67500 universalBlock69000)) (tight_splice (tight_splice universalBlock70500 universalBlock72000) (tight_splice universalBlock73500 universalBlock75000))) (tight_splice (tight_splice (tight_splice universalBlock76500 universalBlock78000) (tight_splice universalBlock79500 universalBlock81000)) (tight_splice (tight_splice universalBlock82500 universalBlock84000) (tight_splice universalBlock85500 universalBlock87000))))))
theorem universal_cover {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S=uniqueSet.toFinset)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (e11 : n.factorization 11=2) :
    small (ordinary n S) 524287⊆uniqueKeep.toFinset :=
  low_tight D big (flag:=true) (fun _ => e11) D.noFive h13 (by decide) shape (by decide +kernel) universal_table
end FiveNoFive
