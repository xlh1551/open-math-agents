import WoodruffDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem woodruff_transfer (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) (mp : 0<M) (cap : M≤2^l)
    (side : WoodruffSide e F.value p M)
    (sw : Nat.log 2 p≤w) (gap : e+4-4*F.cost m+8≤w)
    (uw : elmDistance e (2*F.width)≤w) :
    e≤(10+4*(w+2*l))*tansyLift p := by
  obtain ⟨n,len⟩ := odd.of_dvd_nat dv
  obtain ⟨v,idx⟩ := dv
  have ou : elmDistance e (2*F.width)%2=1 := by
    have := Nat.odd_iff.mp odd
    unfold elmDistance
    omega
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  exact tansy_scale len idx (woodruff_divisor H odd ou idx len mp cap side uw gap
    (tansy_room (show Nat.log 2 p≤w+2*l by omega)) low)

#print axioms woodruff_transfer

end FiveSeedForest
