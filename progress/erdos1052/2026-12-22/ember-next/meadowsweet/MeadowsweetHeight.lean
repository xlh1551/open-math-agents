import MeadowsweetGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem meadow_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (c : MeadowCenter y A q) (cap : padicValNat 2 n≤4*A+4*y) :
    bayHeight d+y+1≤A := by
  have ht := fern_candidate D free
  have hp := (camellia_leaf D free).2.1
  by_contra! bad
  have eq := meadow_gap c hp (by omega) (by omega)
  have size := meadow_size c
  have big := c.large
  have phase := lotus_phase D free (by omega)
  have dv := (dvd_mul_right 16 _).trans c.base
  omega

theorem meadow_oneside {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (base : primorial y∣A) (res : A%4=2) (size : 12*y+60≤A)
    (cap : padicValNat 2 n≤4*A+4*y+1) : bayHeight d+1≤A := by
  have ht := fern_candidate D free
  have hp := (camellia_leaf D free).2.1
  by_contra! bad
  have phase := lotus_phase D free (by omega)
  exact meadow_common (b:=bayHeight d-A) base hp (by omega) (by omega) (by omega) (by omega)

#print axioms meadow_height
#print axioms meadow_oneside

end FiveSeedForest
