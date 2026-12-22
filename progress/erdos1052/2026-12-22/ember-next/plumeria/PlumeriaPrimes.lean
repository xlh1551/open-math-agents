import PlumeriaCycle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pl_11 (path : OrPath d j h a) (high : 5≤h) (phase : h%4=1)
    (length : 6≤a) : h%10=1 := by
  have size : 32≤2^h := Nat.pow_le_pow_right (by decide : 0<2) high
  exact pl_test (p:=11) (r:=2) path (by decide) (by omega) (by decide)
    (by decide) (by omega) length (by decide +kernel)

theorem pl_13 (path : OrPath d j h a) (high : 5≤h) (phase : h%4=1)
    (length : 4≤a) : h%12=1 := by
  have size : 32≤2^h := Nat.pow_le_pow_right (by decide : 0<2) high
  exact pl_test (p:=13) (r:=4) path (by decide) (by omega) (by decide)
    (by decide) (by omega) length (by decide +kernel)

theorem pl_19 (path : OrPath d j h a) (high : 5≤h) (phase : h%4=1)
    (length : 15≤a) : h%18=1 := by
  have size : 32≤2^h := Nat.pow_le_pow_right (by decide : 0<2) high
  exact pl_test (p:=19) (r:=2) path (by decide) (by omega) (by decide)
    (by decide) (by omega) length (by decide +kernel)

theorem pl_29 (path : OrPath d j h a) (high : 5≤h) (phase : h%4=1)
    (length : 21≤a) : h%28=1 := by
  have size : 32≤2^h := Nat.pow_le_pow_right (by decide : 0<2) high
  exact pl_test (p:=29) (r:=4) path (by decide) (by omega) (by decide)
    (by decide) (by omega) length (by decide +kernel)

theorem pl_fixed (path : OrPath d j h a) (high : 5≤h) (phase : h%4=1)
    (length : 21≤a) : 1260∣h-1 := by
  have r₁ := pl_11 path high phase (by omega)
  have r₂ := pl_13 path high phase (by omega)
  have r₃ := pl_19 path high phase (by omega)
  have r₄ := pl_29 path high phase length
  omega

#print axioms pl_11
#print axioms pl_13
#print axioms pl_19
#print axioms pl_29
#print axioms pl_fixed

end FiveSeedForest
