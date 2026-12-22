import WallflowerResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_four (z : ℕ) : xyrisBits (16*z+15)=xyrisBits z+4 := by
  have eq := aralia_join z (show 15<2^4 by decide)
  rw [show (2:ℕ)^4=16 by decide,show xyrisBits 15=4 from aralia_ones 4] at eq
  exact eq

theorem winter_225 : xyrisBits 225=4 ∧ ∀ i : Fin 4, xyrisBits (225-2^i.val)≤7 := by
  decide +kernel

theorem winter_mul (legal : Ivy z) : xyrisBits (15*z)≤xyrisBits z := by
  induction legal with
  | zero => rw [mul_zero]
  | @even z _ ih =>
    rw [mul_left_comm,xyris_even,xyris_even]
    exact ih
  | @ones z _ ih =>
    rw [winter_four,show 15*(16*z+15)=2^4*(15*z)+225 by ring]
    apply (xyris_add _ _).trans
    rw [xyris_pow,winter_225.1]
    omega

theorem winter_power (legal : Ivy z) : 4∣xyrisBits z := by
  induction legal with
  | zero => rw [xyris_zero];exact dvd_zero _
  | even _ ih => rwa [xyris_even]
  | ones _ ih => rw [winter_four];omega

#print axioms winter_four
#print axioms winter_225
#print axioms winter_mul
#print axioms winter_power

end FiveSeedForest
