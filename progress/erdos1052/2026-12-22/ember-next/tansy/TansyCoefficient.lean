import TansyData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tansy_coefficient (big : 256≤a) (le : p≤a) : tansyCoeff p≤256*a^4 := by
  have first : 5*tansySlope p≤46*a^2 := by
    have x : 4*((p+5)/4)≤a+5 := by omega
    have y := Nat.mul_le_mul x le
    have lower := Nat.mul_le_mul_right a big
    rw [add_mul,←pow_two] at y
    rw [←pow_two] at lower
    unfold tansySlope tansyLift
    rw [show 5*(4*(9*((p+5)/4)*p)+1)=45*(4*((p+5)/4)*p)+5 by ring]
    omega
  have next : 5*(3*tansySlope p+1)≤139*a^2 := by
    have := Nat.pow_le_pow_left big 2
    omega
  have step := Nat.mul_le_mul first next
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<25)
  unfold tansyCoeff
  calc
    _ = 5*tansySlope p*(5*(3*tansySlope p+1)) := by ring
    _ ≤ 46*a^2*(139*a^2) := step
    _ = 6394*a^4 := by ring
    _ ≤ 6400*a^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem tansy_factor (bad : PoppyBad e d) (gt : 1<p) (dv : p∣e)
    (big : 256≤a) (le : p≤a) : e<128*a^4*(Nat.log 2 e-12) := by
  have step := (tansy_failure bad gt dv).trans_le
    (Nat.mul_le_mul_right _ (tansy_coefficient big le))
  rw [show (256:ℕ)=2*128 by decide,mul_assoc 2,mul_assoc 2] at step
  omega

open FiveNoFive FiveSuccessorCatalog

theorem tansy_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (gt : 1<p) (dv : p∣padicValNat 2 n)
    (big : 256≤p) (small : 128*p^4*(Nat.log 2 (padicValNat 2 n)-12)≤padicValNat 2 n) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact small.not_gt (tansy_factor (d:=d) ⟨n,S,D,free,rfl,fail⟩ gt dv big le_rfl)

#print axioms tansy_coefficient
#print axioms tansy_factor
#print axioms tansy_height

end FiveSeedForest
