import ZephyrDiagonal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zephyr_repeat {f : ℕ → ℚ} (pos : 0<L) (per : ZephyrLocal L f) (n : ℕ) :
    ∑ x∈range (n*L), f (x+1) = (n:ℚ)*∑ i∈range L, f i := by
  have shift := zephyr_affine pos (Nat.coprime_one_right L) per 1
  simp only [mul_one] at shift
  rw [zephyr_blocks,←shift,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have row : ∀j : ℕ, f (j*L+i+1)=f (i+1) := by
    intro j
    exact per ((show j*L+i ≡ i [MOD L] from
      Nat.add_modEq_right_iff.mpr (dvd_mul_left L j)).add_right 1)
  simp only [row,sum_const,card_range,nsmul_eq_mul]

theorem zephyr_tail {f : ℕ → ℚ} {r : ℚ} (pos : 0<L)
    (per : ZephyrLocal L f) (le : ∀x,f x≤1) (nonneg : 0≤r)
    (whole : ∑ x∈range L, f x ≤ (L:ℚ)*r) (N : ℕ) :
    ∑ x∈range N,f (x+1) ≤ (N:ℚ)*r+L := by
  let n := N/L
  let b := N%L
  have eq : n*L+b=N := by unfold n b;rw [mul_comm,add_comm,Nat.mod_add_div]
  have low : (n:ℚ)*L≤N := by exact_mod_cast (show n*L≤N by omega)
  have tail : ∑ x∈range b, f (n*L+x+1) ≤ (L:ℚ) := by
    calc
      _ ≤ ∑ _x∈range b, (1:ℚ) := sum_le_sum fun _ _ => le _
      _ = (b:ℚ) := by simp
      _ ≤ _ := by exact_mod_cast (Nat.mod_lt N pos).le
  have full := mul_le_mul_of_nonneg_left whole (show (0:ℚ)≤n by positivity)
  rw [←mul_assoc] at full
  conv_lhs => rw [←eq,sum_range_add,zephyr_repeat pos per]
  exact add_le_add (full.trans (mul_le_mul_of_nonneg_right low nonneg)) tail

#print axioms zephyr_repeat
#print axioms zephyr_tail

end FiveSeedForest
