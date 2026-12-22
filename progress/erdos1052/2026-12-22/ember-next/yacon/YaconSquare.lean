import XimeniaExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Z N A Δ q : ℤ}

theorem ya_square (large : 8≤R) (rangeT : 4*R≤T) (high : 3*T≤j)
    (root : A^2=Δ+2^(j+l+2)*q) (cap : |Δ|≤2^(R+3))
    (zs : |Z|≤2^(H+T+R)) (ns : |N|≤2^(H+T+R))
    (dv : (2:ℤ)^H ∣ Z) (close : (2:ℤ)^(H+3*T) ∣ Z*A-N) :
    N^2=Z^2*Δ := by
  have ok : (2:ℤ)^H∣Z*A+N := by
    have le := (pow_dvd_pow (2:ℤ) (show H≤H+3*T by omega)).trans close
    have mul := dvd_mul_of_dvd_left dv A
    exact dvd_add mul ((dvd_sub_right mul).mp le)
  have hi := mul_dvd_mul close ok
  rw [←pow_add] at hi
  have right : (2:ℤ)^(H+3*T+H) ∣ Z^2*(2^(j+l+2)*q) := by
    have dv₂ := mul_dvd_mul dv dv
    rw [←pow_add,←sq] at dv₂
    apply (pow_dvd_pow _ (by omega : H+3*T+H≤H+H+(j+l+2))).trans
    rw [pow_add]
    exact mul_dvd_mul dv₂ (dvd_mul_right _ _)
  have diff : (2:ℤ)^(H+3*T+H) ∣ N^2-Z^2*Δ := by
    convert dvd_sub right hi using 1 <;> try rfl
    linear_combination Z^2*root
  have small : |N^2-Z^2*Δ| < 2^(H+3*T+H) := by
    have h₁ := crocus_prod ns ns
    have h₂ := crocus_prod (crocus_prod zs zs) cap
    rw [←sq] at h₁ h₂
    rw [sub_eq_add_neg]
    rw [←abs_neg (Z^2*Δ)] at h₂
    exact (crocus_sum h₁ h₂).trans_lt
      (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) (by omega))
  exact sub_eq_zero.mp (by
    by_contra ne
    exact (not_lt_of_ge (crocus_le diff ne)) small)

#print axioms ya_square

end FiveSeedForest
