import SaffronAvoid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem saffron_digit (zp : 0<z) (lo : 0<A) (hi : A≤z) (dv : z∣Y+A) :
    Y+A=z*(Y/z+1) := by
  have de := Nat.div_add_mod Y z
  have rem := Nat.mod_lt Y zp
  have cut : z∣Y%z+A := by
    have eq : Y+A=z*(Y/z)+(Y%z+A) := by omega
    rw [eq] at dv
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp dv
  have low := Nat.le_of_dvd (by omega) cut
  have up : Y%z+A≤z := by
    by_contra! high
    have lower := Nat.le_of_dvd (by omega : 0<Y%z+A-z) (Nat.dvd_sub cut (dvd_refl z))
    omega
  rw [mul_add,mul_one]
  omega

theorem saffron_block (base : R*F+1=2^l) (bp : 0<b) (small : b<R)
    (wl : M<F) (wr : N<F) (odd : Odd R)
    (md : R*(Y+M) ≡ R*N+b [MOD 2^l]) :
    Y+M+b*F=2^l*(Y/2^l+1)+N := by
  have first : R*(Y+M+b*F) ≡ R*N [MOD 2^l] := by
    rw [mul_add R (Y+M)]
    apply (md.add_right _).trans
    rw [show R*N+b+R*(b*F)=R*N+b*2^l by rw [←base];ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
  have aux := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right l).symm first
  have bound := Nat.le_mul_of_pos_left F bp
  have upper := Nat.mul_le_mul_right F (show b+1≤R by omega)
  rw [Nat.succ_mul] at upper
  let A := M+b*F-N
  have eq : Y+M+b*F=Y+A+N := by unfold A;omega
  rw [eq] at aux
  have hit := saffron_digit (by positivity : 0<2^l) (by unfold A;omega : 0<A)
    (by unfold A;omega) (Nat.add_modEq_right_iff.mp aux)
  rw [eq,hit]

#print axioms saffron_digit
#print axioms saffron_block

end FiveSeedForest
