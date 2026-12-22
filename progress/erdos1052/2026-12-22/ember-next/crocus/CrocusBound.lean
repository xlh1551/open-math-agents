import CrocusCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}

theorem crocus_nz (cut : CrocusCut j l b Q X Y H Δ)
    (small : |Δ|<X+4*2^(l+b)*H) : X*H+Y≠0 := by
  intro eq
  have id : X*(X+4*2^(l+b)*H)=Δ := by
    linear_combination cut.disc + (4*2^(l+b))*eq
  have xo := cut.ox
  have xp : 0 < |X| := abs_pos.mpr (by omega)
  have pos := (abs_nonneg _).trans_lt small
  rw [←id,abs_mul,abs_of_pos pos] at small
  exact small.not_ge (le_mul_of_one_le_left pos.le (by omega))

theorem crocus_bound (cut : CrocusCut j l b Q X Y H Δ)
    (small : |Δ|<X+4*2^(l+b)*H)
    (q : |Q|≤2^R) (disc : |Δ|≤2^R)
    (y : 2^b*|Y|≤2^(2*a+R)) (rest : 2^b*|X*H+Y|≤2^(L+a+R))
    (start : a+v≤b) (stop : a+v≤L) (low : 4*L≤2*j+R) :
    5*v≤L+6*R+2 := by
  by_cases wide : l+2*b<j
  · obtain ⟨Z,det⟩ := crocus_split cut wide
    rw [det.lin,abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^(l+b)),←mul_assoc,←pow_add] at rest
    have z : 2^(2*b)*|Z|≤2^(L+a+R) :=
      (mul_le_mul_of_nonneg_right (crocus_pow (by omega : 2*b≤b+(l+b))) (abs_nonneg Z)).trans rest
    exact crocus_det_bound det ⟨q,disc,y,z⟩ (by omega) start
  have dv : (2:ℤ)^j ∣ 2^b*(X*H+Y) := by
    rw [eq_sub_of_add_eq' cut.main]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  have nz := mul_ne_zero (by positivity : (2:ℤ)^b≠0) (crocus_nz cut small)
  have lim := crocus_le dv nz
  rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^b)] at lim
  have := (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp (lim.trans rest)
  omega

#print axioms crocus_nz
#print axioms crocus_bound

end FiveSeedForest
