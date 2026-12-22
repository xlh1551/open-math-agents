import HeatherRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem heather_precision (H : HeatherRecord e d j h u v m q k r)
    (short : w≤(u+3)/2) :
    q+e*k ≡ 1+2*r.natAbs^2 [MOD 2^w] := by
  have := H.time
  have := H.far
  exact heather_mod H.time (by omega) (by omega) H.eq

theorem heather_gain (H : HeatherRecord e d j h u v m q k r)
    (path : QuillPath d) (odd : A%2=1) (res : A*e ≡ c [MOD 2^w])
    (wide : Nat.log 2 e≤2*w) (short : w≤(u+3)/2)
    (low : c≤2^L) (high : (3+2*r.natAbs^2)*A≤c*k) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(u+L)+455 := by
  have wu : w≤u := by have := H.time;have := H.far;omega
  have md := heather_precision H short
  have log : 0<Nat.log 2 e := Nat.le_log_of_pow_le (by decide) (by have := H.large;omega)
  have aux : (1+2*r.natAbs^2+2)*A≤c*k := by rwa [show 1+2*r.natAbs^2+2=3+2*r.natAbs^2 by omega]
  exact gorse_apply path H.legal H.ds odd log H.gap wide
    (gorse_size H.lower wu md res aux (by omega) (by omega) low H.upperK.le)

#print axioms heather_precision
#print axioms heather_gain

end FiveSeedForest
