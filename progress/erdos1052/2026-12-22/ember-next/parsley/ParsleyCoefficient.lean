import OreganoData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def parsleyK (a : ℕ) : ℕ := 29*a^2/12

theorem parsley_rate (big : 225≤a) (le : p≤a) : 10*tansyLift p≤23*a^2 := by
  have x : 4*((p+5)/4)≤a+5 := by omega
  have y := Nat.mul_le_mul x le
  have lower := Nat.mul_le_mul_right a big
  rw [add_mul,←pow_two] at y
  rw [←pow_two] at lower
  unfold tansyLift
  rw [show 10*(9*((p+5)/4)*p)=90*((p+5)/4*p) by ring]
  rw [mul_assoc 4] at y
  omega

theorem parsley_slope (big : 225≤a) (le : p≤a) :
    21*tansyLift p≤20*parsleyK a ∧ 8*a+120≤parsleyK a := by
  have rate := parsley_rate big le
  have lower := Nat.mul_le_mul_right a big
  rw [←pow_two] at lower
  unfold parsleyK
  omega

theorem parsley_coeff (big : 225≤a) :
    parsleyK a*(3*parsleyK a+1)≤18*a^4 := by
  have h := Nat.pow_le_pow_left big 2
  have first : 12*parsleyK a≤29*a^2 := by unfold parsleyK;omega
  have second : 12*(3*parsleyK a+1)≤88*a^2 := by omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<144)
  calc
    _ = 12*parsleyK a*(12*(3*parsleyK a+1)) := by ring
    _ ≤ 29*a^2*(88*a^2) := Nat.mul_le_mul first second
    _ = 2552*a^4 := by ring
    _ ≤ 2592*a^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

#print axioms parsley_rate
#print axioms parsley_slope
#print axioms parsley_coeff

end FiveSeedForest
