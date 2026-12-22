import ZelkovaTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def zelkDet (i j l x y z : ℤ) : ℤ := (y-x)*(l*z-i*x)-(z-x)*(j*y-i*x)

theorem zelk_power (step : YlangStep D a) (room : a ≤ t) (odd : Odd (E+D*i))
    (ab : (E+D*i)*x ≡ (E+D*j)*y [MOD 2^t])
    (ac : (E+D*i)*x ≡ (E+D*l)*z [MOD 2^t]) :
    (2:ℤ)^t ∣ zelkDet i j l x y z := by
  have left := Nat.modEq_iff_dvd.mp (zelk_diff step room odd ab)
  have right := Nat.modEq_iff_dvd.mp (zelk_diff step room odd ac)
  have first := Nat.modEq_iff_dvd.mp ab
  have second := Nat.modEq_iff_dvd.mp ac
  have comb := dvd_sub (mul_dvd_mul left second) (mul_dvd_mul right first)
  push_cast at comb
  apply zelk_strip step
  rw [pow_add]
  convert comb using 1 <;> first | rfl | (unfold zelkDet; ring)

theorem zelk_identity (ab : p+(E+D*i)*x=q+(E+D*j)*y)
    (ac : p+(E+D*i)*x=r+(E+D*l)*z) :
    ((E+D*i : ℕ):ℤ)*zelkDet i j l x y z =
      ((p:ℤ)-q)*(l-i:ℤ)*z-((p:ℤ)-r)*(j-i:ℤ)*y := by
  have f : (p:ℤ)+(E+D*i)*x=q+(E+D*j)*y := by exact_mod_cast ab
  have g : (p:ℤ)+(E+D*i)*x=r+(E+D*l)*z := by exact_mod_cast ac
  push_cast
  unfold zelkDet
  linear_combination ((j-i:ℤ)*y) * g - ((l-i:ℤ)*z) * f

#print axioms zelk_power
#print axioms zelk_identity

end FiveSeedForest
