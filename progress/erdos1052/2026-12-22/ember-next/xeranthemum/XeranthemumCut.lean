import XeranthemumEstimate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q X Y H Δ : ℤ}

theorem xer_cut (cut : CrocusCut j l b Q X Y H Δ)
    (small : |Δ|<X+4*2^(l+b)*H)
    (y : 2^b*|Y|≤2^(2*a+(c+2*p+6)))
    (rest : c≤a → 2^b*|X*H+Y|≤2^(L+a+(l+2*p+6)))
    (start : a+v≤b) (stop : a+v≤L) (low : 4*L+2*l≤2*j+c)
    (room : 5*c+4*p+12≤L) :
    v<a+2*(c/2+2*p+7) ∧ 2*v<L-a+(c/2+2*p+7) := by
  have odd := crocus_y_odd cut
  have first : b≤2*a+(c+2*p+6) := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp
    have yp : 0 < |Y| := abs_pos.mpr (by omega)
    have one : 1≤|Y| := by omega
    exact (le_mul_of_one_le_right (by positivity : (0:ℤ)≤2^b) one).trans y
  by_cases past : c≤a
  · have dv : (2:ℤ)^(min j (l+2*b)) ∣ 2^b*(X*H+Y) := by
      rw [eq_sub_of_add_eq' cut.main]
      exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_left _ _)) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right _ _)) _)
    have nz := mul_ne_zero (by positivity : (2:ℤ)^b≠0) (crocus_nz cut small)
    have lim := crocus_le dv nz
    rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^b)] at lim
    have := (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp (lim.trans (rest past))
    omega
  omega

#print axioms xer_cut

end FiveSeedForest
