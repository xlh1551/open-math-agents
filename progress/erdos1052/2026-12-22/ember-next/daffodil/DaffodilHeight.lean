import DaffodilCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem daffodil_height_count (data : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let N := (forest (ordinary n S) d).card
    let j := bayWidth d
    let h := bayHeight d
    25*N^2≤12*e ∨ 12*(e+4-4*h)*(j-h+2-N)^2≤e →
      4*h+Nat.log 2 e≤e+15 := by
  intro e N j h cond
  by_contra! fail
  obtain ⟨short,long⟩ := daffodil_card data free fail
  exact cond.elim short.not_ge long.not_ge

theorem daffodil_height_digits {W : ℕ} (data : Data n S) (free : CamelliaFree n S d)
    (odd : W%2=1) (cap : W≤2^p) :
    let e := padicValNat 2 n
    let L := bayWidth d-bayHeight d+p+1
    let f := poppyWidth e d/2+2*p
    let U := W*(2^bayWidth d-d)
    let n := xyrisBits U
    let r := xyrisBits (2^L-U)
    n*(n+1)+4*f+2<2*L ∨ 4*f+3+(f+3)*r+2*r^2<L →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e L f U N r cond
  by_contra! fail
  obtain ⟨ones,zeros⟩ := daffodil_digits (show PoppyBad e d from
    ⟨n,S,data,free,rfl,fail⟩) odd cap
  exact cond.elim ones.not_gt zeros.not_gt

#print axioms daffodil_height_count
#print axioms daffodil_height_digits

end FiveSeedForest
