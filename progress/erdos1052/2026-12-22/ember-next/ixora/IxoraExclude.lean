import IxoraIndex

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem ixora_exclude (bad : PoppyBad e d)
    (H : HeatherRecord e d (bayWidth d) (bayHeight d) u v m q k r)
    (exactk : c*k=2*r.natAbs^2) (res : e ≡ c [MOD 2^((Nat.log 2 e+1)/2)])
    (cp : 0<c) (big : 8224≤Nat.log 2 e) : False := by
  obtain ⟨room,qp⟩ := ixora_width bad H
  obtain ⟨i,z,qv,oz,zn,far,gap,hi⟩ := ixora_index H exactk res rfl qp cp big
  obtain ⟨dm,Y,legal,val⟩ := ixora_root H qv gap
  have odd : u%2=1 := by have := H.time;omega
  rcases lt_or_ge u (2*i) with high|low
  · exact ixora_high H.legal H.lower.big.le H.eight qv oz dm H.lower.main room far gap
      H.small high
  exact ixora_low legal val qv oz zn dm H.lower.main room far odd (by omega) hi

#print axioms ixora_exclude

end FiveSeedForest
