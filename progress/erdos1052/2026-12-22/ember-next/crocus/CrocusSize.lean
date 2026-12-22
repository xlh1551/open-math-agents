import CrocusIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}

theorem crocus_pow (le : a≤b) : (2:ℤ)^a≤2^b :=
  pow_le_pow_right₀ (by decide) le

theorem crocus_le {x : ℤ} (dvd : (2:ℤ)^i ∣ x) (nz : x≠0) :
    (2:ℤ)^i≤|x| := by
  obtain ⟨y,rfl⟩ := dvd
  have pos : (0:ℤ)<2^i := by positivity
  have yn : y≠0 := right_ne_zero_of_mul nz
  rw [abs_mul,abs_of_pos pos]
  exact le_mul_of_one_le_right pos.le (by have := abs_pos.mpr yn;omega)

theorem crocus_log {x : ℤ} (dvd : (2:ℤ)^i ∣ x) (nz : x≠0)
    (bound : 2^b*|x|≤2^a) : i+b≤a := by
  have le : (2:ℤ)^(i+b)≤2^a := by
    rw [add_comm,pow_add]
    exact (mul_le_mul_of_nonneg_left (crocus_le dvd nz) (by positivity)).trans bound
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp le

theorem crocus_add {x y : ℤ} (hx : 2^b*|x|≤2^a) (hy : 2^b*|y|≤2^c) :
    2^b*|x+y|≤2^(max a c+1) := by
  have h₁ := hx.trans (crocus_pow (le_max_left a c))
  have h₂ := hy.trans (crocus_pow (le_max_right a c))
  have h₃ := mul_le_mul_of_nonneg_left (abs_add_le x y) (by positivity : (0:ℤ)≤2^b)
  rw [mul_add] at h₃
  rw [pow_succ]
  omega

theorem crocus_mul {x y : ℤ} (hx : 2^b*|x|≤2^a) (hy : 2^d*|y|≤2^c) :
    2^(b+d)*|x*y|≤2^(a+c) := by
  rw [abs_mul,pow_add,pow_add,mul_mul_mul_comm]
  exact mul_le_mul hx hy (by positivity) (by positivity)

theorem crocus_dvd_min {x y : ℤ} (hx : (2:ℤ)^i ∣ x-y)
    (hy : (2:ℤ)^w ∣ y) : (2:ℤ)^(min i w) ∣ x := by
  exact (dvd_sub_left ((pow_dvd_pow _ (min_le_right i w)).trans hy)).mp
    ((pow_dvd_pow _ (min_le_left i w)).trans hx)

#print axioms crocus_pow
#print axioms crocus_le
#print axioms crocus_log
#print axioms crocus_add
#print axioms crocus_mul
#print axioms crocus_dvd_min

end FiveSeedForest
