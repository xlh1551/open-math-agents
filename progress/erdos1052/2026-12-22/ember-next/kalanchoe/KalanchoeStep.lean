import KalanchoeRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {X Y Z : ℤ}

theorem ka_step_mul (id : (q:ℤ)*X-Y=(2:ℤ)^w*Z) (qq : q ≡ a [MOD 15])
    (xx : X ≡ x [ZMOD 15]) (yy : Y ≡ y [ZMOD 15]) (low : y<15) :
    Z ≡ (((a*x+15-y)*2^(4-w%4))%15:ℕ) [ZMOD 15] := by
  have unit := Int.natCast_modEq_iff.mpr (ka_unit w)
  push_cast at unit
  have u := (unit.mul_left Z).symm
  rw [mul_one,←mul_assoc,mul_comm Z,←id] at u
  have a1 : (q:ℤ) ≡ a [ZMOD 15] := Int.natCast_modEq_iff.mpr qq
  have b1 := (a1.mul xx).sub yy
  have b2 : (q:ℤ)*X-Y ≡ (↑(a*x+15-y:ℕ):ℤ) [ZMOD 15] := by
    apply b1.trans
    rw [Nat.cast_sub (by omega : y≤a*x+15),Nat.cast_add,Nat.cast_mul]
    unfold Int.ModEq
    omega
  apply u.trans
  apply (b2.mul_right _).trans
  have md := Int.natCast_modEq_iff.mpr (Nat.mod_modEq ((a*x+15-y)*2^(4-w%4)) 15).symm
  rw [Nat.cast_mul,Nat.cast_pow] at md
  exact md

theorem ka_transition (ou : Odd u) (id : (q:ℤ)*X-Y=(2:ℤ)^w*Z)
    (qq : q ≡ kaQ (j%4) (u%4) [MOD 15])
    (xx : X ≡ kaX (j%4) (u%4) (n%24) [ZMOD 15])
    (yy : Y ≡ kaY (j%4) (u%4) (n%24) [ZMOD 15]) :
    Z ≡ kaZ (j%4) (u%4) (n%24) (w%4) [ZMOD 15] := by
  have step := ka_step _ (Nat.mod_lt j (by decide)) _ (Nat.mod_lt u (by decide))
    (by have := Nat.odd_iff.mp ou;omega) _ (Nat.mod_lt n (by decide))
  exact ka_step_mul id qq xx yy step.2.1

#print axioms ka_step_mul
#print axioms ka_transition

end FiveSeedForest
