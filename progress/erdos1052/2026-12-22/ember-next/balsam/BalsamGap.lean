import AcanthusWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Y M Z A Δ q : ℤ}

theorem bm_two (x : ℤ) : |2*x|=2*|x| := by rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]

theorem bm_gap (low : (2:ℤ)^k≤|Y|) (high : |Y|≤2^(k+T+R))
    (small : |Y-M|≤2^(k-2*T+R+2)) (wide : 2*T≤k) (room : R+2<2*T)
    (dv : (2:ℤ)^a∣Y-M) (ne : Y^2-M^2≠0) :
    (2:ℤ)^(a+k)≤|Y^2-M^2| ∧ |Y^2-M^2|≤2^(2*k-T+2*R+4) := by
  have lt := small.trans_lt (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) (by omega : k-2*T+R+2<k))
  have nz : Y-M≠0 := by
    intro eq
    apply ne
    rw [sub_eq_zero.mp eq,sub_self]
  have le := crocus_le dv nz
  have one := abs_add_le (Y+M) (Y-M)
  rw [show Y+M+(Y-M)=2*Y by ring,bm_two] at one
  have two := abs_add_le (2*Y) (-(Y-M))
  rw [show 2*Y+ -(Y-M)=Y+M by ring,bm_two,abs_neg] at two
  have bound : |Y|≤|Y+M| := by omega
  have cap : |Y+M|≤2^(k+T+R+2) := by
    rw [pow_add (2:ℤ) (k+T+R) 2]
    norm_num
    omega
  rw [sq_sub_sq,abs_mul]
  constructor
  · rw [pow_add,mul_comm]
    exact mul_le_mul (low.trans bound) le (by positivity) (abs_nonneg _)
  rw [←abs_mul]
  exact (crocus_prod cap small).trans (crocus_pow (by omega))

theorem bm_impossible (large : c+8≤R) (time : 4*R≤T) (size : 6*T≤L) (pos : k=a+L)
    (width : 4*L≤2*j+c)
    (low : (2:ℤ)^k≤|Y|) (high : |Y|≤2^(k+T+R)) (small : |Y-M|≤2^(k-2*T+R+2))
    (mz : (2:ℤ)^k∣M) (yd : (2:ℤ)^a∣Y)
    (zs : |Z|≤2^(a+T+R)) (zd : (2:ℤ)^a∣Z) (zn : Z≠0)
    (dn : Δ≠0) (cap : |Δ|≤2^(c+3)) (root : Y^2=Z^2*(Δ+2^(j+l+2)*q)) : False := by
  have m := mul_dvd_mul mz mz
  rw [←pow_add,←sq] at m
  have z := mul_dvd_mul zd zd
  rw [←pow_add,←sq] at z
  have qd := mul_dvd_mul z (dvd_mul_right ((2:ℤ)^(j+l+2)) q)
  rw [←pow_add] at qd
  have dv : (2:ℤ)^(2*k-c)∣(Y^2-M^2)-Z^2*Δ := by
    rw [root,mul_add,show Z^2*Δ+Z^2*(2^(j+l+2)*q)-M^2-Z^2*Δ=Z^2*(2^(j+l+2)*q)-M^2 by ring]
    exact dvd_sub ((pow_dvd_pow _ (by omega)).trans qd) ((pow_dvd_pow _ (by omega)).trans m)
  have gap := bm_gap low high small (by omega) (by omega)
    (dvd_sub yd ((pow_dvd_pow (2:ℤ) (by omega)).trans mz))
  have ds := crocus_prod (crocus_prod zs zs) cap
  rw [←sq] at ds
  have lim : |Z^2*Δ|<2^(a+k) :=
    ds.trans_lt (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) (by omega))
  have up : |Y^2-M^2|≤2^(2*k-T+2*R+4) := by
    by_cases eq : Y^2-M^2=0
    · rw [eq,abs_zero];positivity
    exact (gap eq).2
  have eq : Y^2-M^2=Z^2*Δ := by
    by_contra no
    have le := crocus_le dv (sub_ne_zero.mpr no)
    rw [sub_eq_add_neg] at le
    rw [←abs_neg (Z^2*Δ)] at ds
    have small' := crocus_sum up ds
    exact (not_lt_of_ge (le.trans small')) (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) (by omega))
  have nz : Y^2-M^2≠0 := by rw [eq];exact mul_ne_zero (pow_ne_zero _ zn) dn
  exact (not_lt_of_ge (gap nz).1) (by rwa [eq])

#print axioms bm_two
#print axioms bm_gap
#print axioms bm_impossible

end FiveSeedForest
