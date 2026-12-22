import ZephyrLocal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zephyr_expand (ne : g%p≠4) (x : ℕ) :
    zephyrWeight g p x*zephyrWeight g p x=
      (2/(p:ℚ))^2+(1-4/(p:ℚ))*zephyrMark p g x := by
  unfold zephyrWeight
  rcases zephyr_binary ne x with h|h <;> rw [h] <;> ring

theorem zephyr_second (pp : p.Prime) (big : 4<p) (ne : g%p≠4) :
    ∑ x∈range p,zephyrWeight g p x*zephyrWeight g p x=2-4/(p:ℚ) := by
  have pos : (p:ℚ)≠0 := by exact_mod_cast pp.ne_zero
  simp only [zephyr_expand ne]
  rw [sum_add_distrib,←Finset.mul_sum,zephyr_mark_sum pp big,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

theorem zephyr_second_le (pp : p.Prime) (big : 4<p) (ne : g%p≠4) :
    ∑ x∈range p,zephyrWeight g p x*zephyrWeight g p x≤2 := by
  rw [zephyr_second pp big ne]
  exact sub_le_self _ (by positivity)

#print axioms zephyr_expand
#print axioms zephyr_second
#print axioms zephyr_second_le

end FiveSeedForest
