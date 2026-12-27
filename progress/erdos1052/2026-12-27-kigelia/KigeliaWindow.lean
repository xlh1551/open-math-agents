import KigeliaSign
import KigeliaCaps

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem kgl_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤t+1) (odd : Odd t)
    (ha : 2^(t-12)<(30*(a+1))^2) (hb : 2^(3*t-100)<(30*(b+1))^2)
    (hc : 2^(t-12)<(120*(c+1))^2) (test : kglClear (p%4096) a b c=true) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  obtain ⟨_,ou,w,pos,alts⟩ := kgl_failure D free pp fac bad
  have ot := Nat.odd_iff.mp odd
  have hu := Nat.odd_iff.mp ou
  have le : elmDistance (padicValNat 2 n) (2*bayWidth d)≤t := by omega
  obtain ⟨lo,neg,hi⟩ := kgl_checked (p:=p) pos test
  rcases alts with ⟨_,_,sq,hit⟩|⟨_,_,sq,hit⟩|⟨_,sq,hit⟩
  · exact lo (kgl_cap sq (by omega) ha) hit
  · exact neg (kgl_cap sq (by omega) hb) hit
  · exact hi (kgl_cap sq (by omega) hc) hit

#print axioms kgl_height

end FiveSeedForest
