import ZygophyllumWitness

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zph_small (mz : m≤8*Z^2) (rm : r≤m*p)
    (small : 16*q^2<B*(p*r)) (sq : H^2=2*B) : 2*q<p*(Z*H) := by
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a:=4)
  rw [show 4*(2*q)^2=16*q^2 by ring]
  apply small.trans_le
  have rt := rm.trans (Nat.mul_le_mul_right p mz)
  apply (Nat.mul_le_mul_left B (Nat.mul_le_mul_left p rt)).trans
  exact le_of_eq (by rw [mul_pow p,mul_pow Z,sq];ring)

theorem zph_magnitude (pos : 0 < p) (zp : 1≤Z) (mz : m≤8*Z^2) (rm : r≤m*p)
    (ou : u%2=1) (hh : H=2^((u+1)/2)) (hp : 2*H≤p) (alt : C=1 ∨ C=2^u)
    (small : 16*q^2<2^u*(p*r)) (zero : a=0 ∨ b=0)
    (eq : 2*q+2*H+p*b=2*(1+2^u)+C+p*a) : max a b≤Z*H := by
  have sq : H^2=2*2^u := by
    rw [hh,←pow_mul,show (u+1)/2*2=u+1 by omega,pow_succ']
  have qx := zph_small mz rm small sq
  have bl : 2≤2^u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1≤u by omega)
  have hl : H≤2^u := by rw [hh];exact Nat.pow_le_pow_right (by decide) (by omega)
  have bx : 4*2^u≤p*(Z*H) := by
    calc
      _ = 2*H*H := by rw [mul_assoc,←pow_two,sq];ring
      _ ≤ _ := Nat.mul_le_mul hp (Nat.le_mul_of_pos_left _ zp)
  apply Nat.le_of_mul_le_mul_left _ pos
  rcases zero with ha|hb
  · rw [ha,mul_zero] at eq
    rw [ha,max_eq_right (Nat.zero_le _)]
    omega
  rw [hb,mul_zero] at eq
  rw [hb,max_eq_left (Nat.zero_le _)]
  omega

#print axioms zph_small
#print axioms zph_magnitude

end FiveSeedForest
