import ZephyrMark

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zephyr_binary (ne : g%p≠4) (x : ℕ) :
    zephyrMark p g x=0 ∨ zephyrMark p g x=1 := by
  unfold zephyrMark zephyrDelta
  by_cases hit : x%p=0
  · have md : x*4+g ≡ g [MOD p] :=
      Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hit) _)
    simp [hit,show (x*4+g)%p=g%p from md,ne]
  by_cases other : (x*4+g)%p=4 <;> simp [hit,other]

theorem zephyr_abs (big : 4<p) (ne : g%p≠4) (x : ℕ) :
    |zephyrWeight g p x|≤1 := by
  have hp : (4:ℚ)<p := by exact_mod_cast big
  have pos : 0<(p:ℚ) := by linarith
  have lo : (0:ℚ)≤2/p := by positivity
  have hi : (2:ℚ)/p≤1 := (div_le_iff₀ pos).mpr (by linarith)
  unfold zephyrWeight
  rcases zephyr_binary ne x with h|h <;> rw [h,abs_le] <;> constructor <;> linarith

theorem zephyr_zero (pp : p.Prime) (big : 4<p) (g : ℕ) :
    ∑ x∈range p,zephyrWeight g p x=0 := by
  have pos : (p:ℚ)≠0 := by exact_mod_cast pp.ne_zero
  unfold zephyrWeight
  rw [sum_sub_distrib,zephyr_mark_sum pp big,sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ pos,sub_self]

#print axioms zephyr_binary
#print axioms zephyr_abs
#print axioms zephyr_zero

end FiveSeedForest
