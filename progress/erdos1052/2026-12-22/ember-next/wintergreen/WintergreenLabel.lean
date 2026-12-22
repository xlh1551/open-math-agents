import WintergreenRemove

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_label (legal : Ivy (R-1)) (odd : R%2=1) :
    xyrisBits (15*R)≤xyrisBits R+3 := by
  have hit : 15*R=15*(R-1)+15 := by omega
  rw [hit]
  apply (xyris_add _ _).trans
  rw [show xyrisBits 15=4 from aralia_ones 4,aralia_odd odd]
  have := winter_mul legal
  omega

theorem winter_loss (legal : Ivy (R-1)) (odd : R%2=1)
    (low : 2^y≤R) (drop : xyrisBits (R-2^y)<xyrisBits R) :
    xyrisBits (15*R-2^y)≤xyrisBits R+6 := by
  by_cases zero : y=0
  · rw [zero,pow_zero,show 15*R-1=15*(R-1)+14 by omega]
    apply (xyris_add _ _).trans
    have := winter_mul legal
    have := xyris_upper (show 14<2^4 by decide)
    rw [aralia_odd odd]
    omega
  have ev := dvd_pow_self 2 zero
  have lt : 2^y≤R-1 := by omega
  rw [aralia_odd (show (R-2^y)%2=1 by omega),aralia_odd odd,
    show R-2^y-1=R-1-2^y by omega] at drop
  rw [show 15*R-2^y=15*(R-1)-2^y+15 by omega]
  apply (xyris_add _ _).trans
  rw [show xyrisBits 15=4 from aralia_ones 4,aralia_odd odd]
  have := winter_remove legal lt (by omega)
  omega

#print axioms winter_label
#print axioms winter_loss

end FiveSeedForest
