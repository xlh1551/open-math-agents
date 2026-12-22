import SnowdropOffset

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem snowdrop_width (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (odd : A%2=1) {c : ℤ}
    (ap : A≤2^L) (cp : c.natAbs≤2^L) :
    let e := padicValNat 2 n
    let s := Nat.log 2 e
    let b := e-2*bayWidth d-s
    (A:ℤ)*e ≡ c [ZMOD 2^s] →
    589+5*(b+L)<18*Nat.log 2 s →
    4*bayHeight d+s≤e+15 := by
  intro e s b res narrow
  by_contra! fail
  have high := snowdrop_signed (d:=d) ⟨n,S,D,free,rfl,fail⟩ ep odd ap cp res
  exact high.not_gt narrow

#print axioms snowdrop_width

end FiveSeedForest
