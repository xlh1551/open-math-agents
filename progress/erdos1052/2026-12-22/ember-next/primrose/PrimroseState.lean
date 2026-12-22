import OsmanthusExpansion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {ξ δ : ℤ} {J : ℕ}

structure Primrose (D d J : ℕ) (ξ : ℤ) (i z : ℕ) : Prop where
  pos : 0<z
  bound : z<D
  cop : D.Coprime z
  residue : (2:ℤ)^i*z ≡ -ξ [ZMOD D]
  bits : D*((d-1)/2^i)+z ≡ 0 [MOD 2^(J-i)]

theorem primrose_coprime (cop : D.Coprime ξ.natAbs)
    (eq : (2:ℤ)^i*z=(D:ℤ)*a-ξ) : D.Coprime z := by
  let g := D.gcd z
  have gd : (g:ℤ)∣D := by exact_mod_cast Nat.gcd_dvd_left D z
  have gz : (g:ℤ)∣z := by exact_mod_cast Nat.gcd_dvd_right D z
  have gx : (g:ℤ)∣ξ := by
    rw [show ξ=(D:ℤ)*a-2^i*z by omega]
    exact dvd_sub (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_right gz _)
  have gn := Int.natAbs_dvd_natAbs.mpr gx
  rw [Int.natAbs_natCast] at gn
  exact Nat.eq_one_of_dvd_one (show g∣1 by
    rw [←cop.gcd_eq_one];exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) gn)

theorem primrose_bounds (ap : 1≤a) (al : a≤2^i) (sz : ξ.natAbs<2^i)
    (eq : (2:ℤ)^i*δ=(D:ℤ)*a-ξ) : 0≤δ ∧ δ≤D := by
  have lo := Nat.le_mul_of_pos_right D ap
  have hi := Nat.mul_le_mul_left D al
  have pos : (0:ℤ)<2^i := by positivity
  have pow : (2:ℤ)^i=↑((2:ℕ)^i) := by norm_cast
  have high : (ξ:ℤ)<2^i := by omega
  have low : -(2:ℤ)^i<ξ := by omega
  have left : (D:ℤ)≤(D:ℤ)*a := by exact_mod_cast lo
  have right : (D:ℤ)*a≤(D:ℤ)*2^i := by exact_mod_cast hi
  constructor
  · by_contra! neg
    have aux := mul_le_mul_of_nonneg_left (show δ≤ -1 by omega) pos.le
    omega
  by_contra! gt
  have aux := mul_le_mul_of_nonneg_left (show (D:ℤ)+1≤δ by omega) pos.le
  rw [mul_add,mul_one,mul_comm _ (D:ℤ)] at aux
  omega

#print axioms primrose_coprime
#print axioms primrose_bounds

end FiveSeedForest
