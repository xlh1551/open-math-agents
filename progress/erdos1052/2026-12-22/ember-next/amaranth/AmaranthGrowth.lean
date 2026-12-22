import ZelkovaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem amaranth_poly (h j : ℕ) :
    (j+1)^h ≤ 2^((h+4)*h)*2^j := by
  let s := Nat.log 2 (j+1)
  have up : j+1 < 2^(s+1) := Nat.lt_pow_succ_log_self (by decide) _
  apply (Nat.pow_le_pow_left up.le h).trans
  rw [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  by_cases small : s+1 ≤ h+4
  · exact (Nat.mul_le_mul_right h small).trans (Nat.le_add_right _ _)
  have sqr := (valerian_growth (show 4 ≤ s by omega)).trans
    (Nat.pow_log_le_self 2 (by omega : j+1≠0))
  have inc := Nat.mul_le_mul_left (s+1) (show h+1 ≤ s by omega)
  rw [mul_add,add_mul _ 1 s,one_mul,mul_one] at inc
  rw [sq] at sqr
  omega

theorem amaranth_local (h j : ℕ) (low : 2 ≤ p) :
    (j+1)^h ≤ (if p < 2^h then 2^((h+4)*h) else 1)*p^j := by
  split
  · exact (amaranth_poly h j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low j))
  next large =>
    rw [one_mul]
    have lo : j+1 ≤ 2^j := Nat.lt_two_pow_self
    apply (Nat.pow_le_pow_left lo h).trans
    rw [←pow_mul,mul_comm j h,pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt large) j

#print axioms amaranth_poly
#print axioms amaranth_local

end FiveSeedForest
