import HawthornNear

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem haw_lower_power (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (time : u=2*t+1) (dyad : R.natAbs=2^k) :
    (q:ℤ)≠1+2*(2^t-R)^2 := by
  rcases le_or_gt 8 k with lg|sm
  · have dv : (2:ℤ)^k∣R := by
      rw [←dvd_abs,←Int.natCast_natAbs,dyad]
      push_cast
      exact dvd_refl _
    exact haw_lower bad H time lg lg (by omega) (by omega) (by omega) dv
  have := Nat.pow_le_pow_right (by decide : 0<2) (show k≤7 by omega)
  exact haw_lower_small bad H time (by omega)

#print axioms haw_lower_power

end FiveSeedForest
