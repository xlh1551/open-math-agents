import ZygadenusTest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zyg_reverse (hg : g=1 ∨ g=15) (test : ZygCheck g p r u 1 V F Q) :
    V≤Q+120*p := by
  have guard : 1*(1+2^u)+(V+F)≤1*Q+0+p*zygBeta g p (V+F) 0 := (test 1 (by decide)).2
  rw [one_mul,one_mul,add_zero] at guard
  have le := Nat.mul_le_mul_left p (zyg_beta_le hg p (V+F) 0)
  rw [Nat.mul_comm p 120] at le
  have pos : 0<2^u := by positivity
  omega

theorem zyg_cap (hg : g=1 ∨ g=15)
    (test : ZygCheck g p r u 1 (2^(t+u)) F (2^36*2^u)) :
    2^t≤2^42+120*p := by
  have le := zyg_reverse hg test
  rw [pow_add] at le
  have up : 0<2^u := by positivity
  apply Nat.le_of_mul_le_mul_right _ up
  rw [add_mul]
  exact le.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide))
    (Nat.le_mul_of_pos_right _ up))

#print axioms zyg_reverse
#print axioms zyg_cap

end FiveSeedForest
