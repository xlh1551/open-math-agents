import QuisqualisDepth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qis_exclude (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0)
    (right : t+17≤2*a+2) (mp : 0<M) (dvd : M∣pavC d t)
    (start : B+2≤t) (short : t≤a+B) (check : qisWalk M B 0=false) : False := by
  have off := H.offset
  have ou := H.ou
  have low := pav_below bad H (by omega) zero (by omega : t-B≤a)
  have line := pav_line bad H tp floor cap zero
  have lt := pav_bound H (by omega : t≤m)
  have ok : ∀ i, 2 ≤ i → i≤t → qisOK (pavC d i)=true := by
    intro i st it
    exact qis_ok bad H tp floor cap zero right st (by omega)
  have hit := qis_walk (i:=t-B) (r:=B) bad H mp (by omega) ok (by omega) dvd (by omega) (by omega)
  rw [low,check] at hit
  contradiction

theorem qis_nineteen (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0) (right : t+17≤2*a+2) :
    40755∣pavC d t := by
  have lg := H.large
  have first := (qis_multiple bad H tp floor cap zero (by omega)).2
  have more := (qis_prime (p:=19) bad H tp floor cap zero
    (by unfold jncPrimitive;decide +kernel) (by omega) (by omega) right).2.1
  exact (show Nat.Coprime 2145 19 by decide).mul_dvd_of_dvd_of_dvd first more

theorem qis_cut19 (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 55≤t)
    (short : t≤a+48) (right : t+17≤2*a+2) (cap : a≤t-1) :
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  have off := H.offset
  apply pav_upper bad H (by omega)
  intro zero
  have dvd := qis_nineteen bad H (by omega) (by omega) cap zero right
  exact qis_exclude bad H (by omega) (by omega) cap zero right (by decide) dvd (by omega)
    short qis_check19

theorem qis_cut29 (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 55≤t)
    (short : t≤a+53) (right : t+27≤2*a+2) (cap : a≤t-1) :
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  have off := H.offset
  have lg := H.large
  apply pav_upper bad H (by omega)
  intro zero
  have first := qis_nineteen bad H (by omega) (by omega) cap zero (by omega)
  have more := (qis_prime (p:=29) bad H (by omega) (by omega) cap zero
    (by unfold jncPrimitive;decide +kernel) (by omega) (by omega) right).2.1
  have dvd : 1181895∣pavC d t :=
    (show Nat.Coprime 40755 29 by decide).mul_dvd_of_dvd_of_dvd first more
  exact qis_exclude bad H (by omega) (by omega) cap zero (by omega) (by decide) dvd (by omega)
    short qis_check29

#print axioms qis_exclude
#print axioms qis_nineteen
#print axioms qis_cut19
#print axioms qis_cut29

end FiveSeedForest
