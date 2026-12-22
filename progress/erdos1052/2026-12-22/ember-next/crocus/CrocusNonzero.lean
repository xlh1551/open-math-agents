import CrocusSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}

structure CrocusEst (a b L R : ℕ) (Q Y Z Δ : ℤ) : Prop where
  q : |Q|≤2^R
  disc : |Δ|≤2^R
  y : 2^b*|Y|≤2^(2*a+R)
  z : 2^(2*b)*|Z|≤2^(L+a+R)

theorem crocus_nonzero (det : CrocusDet i w Q X Y H Z Δ)
    (bd : CrocusEst a b L R Q Y Z Δ) (hi : b≤ i)
    (nz : Y^2+Δ*Z≠0) :
    3*b≤max (4*a) (L+a)+4*R+2 := by
  obtain ⟨r,hr,eq⟩ := crocus_parity det
  have dv : (2:ℤ)^(i+1) ∣ Y^2+Δ*Z-Q*2^w*Δ := ⟨_,eq⟩
  have nd : Y^2+Δ*Z-Q*2^w*Δ≠0 := by
    rw [eq]
    exact mul_ne_zero (by positivity) (by omega)
  have qd : (2:ℤ)^w ∣ Q*2^w*Δ := by
    rw [mul_comm Q,mul_assoc]
    exact dvd_mul_right _ _
  have disc : 2^0*|Δ|≤2^R := by simpa using bd.disc
  have up := crocus_add (crocus_mul bd.y bd.y)
    (show 2^(b+b)*|Δ*Z|≤2^(R+(L+a+R)) by
      simpa only [zero_add,two_mul] using crocus_mul disc bd.z)
  rw [←sq] at up
  have low := crocus_log (crocus_dvd_min dv qd) nz up
  have neg : 2^(b+b)*|-(Q*2^w*Δ)|≤2^(b+b+w+(R+R)) := by
    rw [abs_neg,mul_comm Q,mul_assoc (2^w),abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^w),
      ←mul_assoc,←pow_add,pow_add _ (b+b+w)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_mul,pow_add]
    exact mul_le_mul bd.q bd.disc (abs_nonneg _) (by positivity)
  have diff := crocus_add up neg
  rw [←sub_eq_add_neg] at diff
  have high := crocus_log dv nd diff
  omega

#print axioms crocus_nonzero

end FiveSeedForest
