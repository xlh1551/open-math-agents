import ZelkovaDet

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zelk_abs (one : x < 2^k) (two : y < 2^k) :
    |(x:ℤ)-y| ≤ 2^k := by
  have f : (x:ℤ) < 2^k := by exact_mod_cast one
  have g : (y:ℤ) < 2^k := by exact_mod_cast two
  rw [abs_le]
  omega

theorem zelk_side (one : p < 2^(s+A-r)) (two : q < 2^(s+A-r)) (short : r ≤ A)
    (hi : i < 2^w) (hl : l < 2^w) (cap : z < 2^(r+1)) :
    |((p:ℤ)-q)*(l-i:ℤ)*z| ≤ 2^(s+w+A+1) := by
  have small := zelk_abs cap (by positivity : 0 < 2^(r+1))
  simp only [Nat.cast_zero,sub_zero] at small
  exact (crocus_prod (crocus_prod (zelk_abs one two) (zelk_abs hl hi)) small).trans
    (crocus_pow (by omega))

theorem zelk_zero {δ : ℤ} (large : (2:ℕ)^s ≤ e) (dv : (2:ℤ)^(w+A+4) ∣ δ)
    (small : |(e:ℤ)*δ| ≤ 2^(s+w+A+2)) : δ=0 := by
  by_contra ne
  have low : (2:ℤ)^s ≤ e := by exact_mod_cast large
  have hit := mul_le_mul low (crocus_le dv ne) (by positivity) (by positivity)
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ e)] at small
  have bad := hit.trans small
  rw [←pow_add] at bad
  exact (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) (by omega : s+w+A+2<s+(w+A+4))).not_ge bad

#print axioms zelk_abs
#print axioms zelk_side
#print axioms zelk_zero

end FiveSeedForest
