import FoxgloveBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem fox_size (time : 2*t=u+1) (big : 180 < |R|)
    (eq : (q:ℤ)=2^u+(1-2^t*R)^2) :
    (16:ℤ)*q≤33*2^u*R^2 := by
  have le : 2≤2^t := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤t by omega)
  have aux := eust_scale time le (M:=R.natAbs) (by rw [Int.natCast_natAbs])
  rw [Int.natCast_natAbs,←eq] at aux
  have bd : 4*((2:ℤ)^2+2*(2*|R|+1)^2)≤33*R^2 := by
    rw [←sq_abs R]
    nlinarith
  norm_num at aux
  linarith only [aux,mul_le_mul_of_nonneg_left bd (by positivity : (0:ℤ)≤2^u)]

theorem fox_growth (time : 2*t=u+1) (big : 180 < |R|)
    (eq : (q:ℤ)=2^u+(1-2^t*R)^2) (middle : 9*(2^u)^2<8*q)
    (base : 2^g*2^u<16*q^2) :
    (6:ℤ)*2^u<11*R^2 ∧ (2:ℤ)^g<128*R^6 := by
  have size := fox_size time big eq
  have mid : (9:ℤ)*(2^u)^2<8*q := by exact_mod_cast middle
  have lim : (6:ℤ)*2^u<11*R^2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℤ)≤2^u)
    linarith only [mid,size]
  refine ⟨lim,?_⟩
  have bd : (2:ℤ)^g*2^u<16*(q:ℤ)^2 := by exact_mod_cast base
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℤ)≤2^u)
  linarith only [bd,pow_le_pow_left₀ (by positivity) size 2,
    mul_le_mul_of_nonneg_right lim.le (by positivity : (0:ℤ)≤2^u*R^4),
    show (0:ℤ)≤2^u*R^6 by positivity]

#print axioms fox_size
#print axioms fox_growth

end FiveSeedForest
