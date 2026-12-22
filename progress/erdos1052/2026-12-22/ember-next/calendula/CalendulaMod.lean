import CalendulaHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem calendula_bit (hit : 2^a ≡ x [MOD e]) (chk : x^2*2^i%e=y) (step : b=a*2+i) :
    2^b ≡ y [MOD e] := by
  rw [step,pow_add,pow_mul]
  apply ((hit.pow 2).mul_right (2^i)).trans
  change x^2*2^i%e=y%e
  rw [←chk,Nat.mod_mod]

theorem calendula_signed {R : ℤ} (hit : 2^a ≡ x [MOD e]) (time : a=e/2)
    (last : (x:ℤ) ≡ R [ZMOD e]) : (2:ℤ)^(e/2) ≡ R [ZMOD e] := by
  have aux := Int.natCast_modEq_iff.mpr hit
  rw [Nat.cast_pow,Nat.cast_ofNat,time] at aux
  exact aux.trans last

#print axioms calendula_bit
#print axioms calendula_signed

end FiveSeedForest
