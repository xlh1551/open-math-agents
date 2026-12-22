import ParsleyCoefficient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem parsley_absorb (big : 225≤a) (le : p≤a)
    (far : 20*(G+15)≤w) (cap : e≤(w+G+15)*tansyLift p) : e≤parsleyK a*w := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<20)
  calc
    _ ≤ 20*((w+G+15)*tansyLift p) := Nat.mul_le_mul_left _ cap
    _ = 20*(w+G+15)*tansyLift p := by ring
    _ ≤ 21*w*tansyLift p := Nat.mul_le_mul_right _ (by omega)
    _ = 21*tansyLift p*w := by ring
    _ ≤ 20*parsleyK a*w := Nat.mul_le_mul_right _ (parsley_slope big le).1
    _ = _ := by ring

theorem parsley_gap (big : 225≤a) (le : p≤a) (gp : 3≤G) :
    let w := max (8*Nat.log 2 p+16) (120*G)
    20*(G+15)≤w ∧ w≤parsleyK a*G ∧ 100*(G+8)≤parsleyK a*w := by
  intro w
  have l := (parsley_slope big le).2
  have lg : Nat.log 2 p≤p := Nat.log_le_self _ _
  have left : 8*a+120≤parsleyK a*G := l.trans (Nat.le_mul_of_pos_right _ (by omega))
  have right := Nat.mul_le_mul_right G (show 120≤parsleyK a by omega)
  have low := Nat.mul_le_mul_right w (show 100≤parsleyK a by omega)
  unfold w at *
  omega

theorem parsley_small (low : p<23) (big : 225≤a) : tansyCoeff p≤18*a^4 := by
  have b : tansyLift p≤9*6*22 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have h : tansySlope p≤4753 := by unfold tansySlope;omega
  exact (Nat.mul_le_mul h (show 3*tansySlope p+1≤14260 by omega)).trans
    ((show 4753*14260≤18*225^4 by decide).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _)))

#print axioms parsley_absorb
#print axioms parsley_gap
#print axioms parsley_small

end FiveSeedForest
