import TithoniaSlack

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tth_index (large : 2^370≤p) (mz : m+1≤64*3^2) (gap : r=m*p+g)
    (gp : g≤p) (le : u≤256) (ou : u%2=1) (hh : H=2^((u+1)/2))
    (td : T≤p) (small : 16*q^2<2^u*(p*r)) (slack : C*T^2=2^(512-v))
    (zero : a=0 ∨ b=0) (sg : E=2*H*T ∧ F=0 ∨ E=0 ∧ F=2*H*T)
    (eq : q+E+8*p*b=1+2^u+2*C*T^2+F+8*p*a) :
    a<2^128 ∧ b<2^128+2^(140-v) := by
  have bl : 2^u≤H^2 := by
    rw [hh,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have qx := sld_small mz gap gp small bl
  rw [show 2*(p*(3*H))=6*(p*H) by ring] at qx
  have hd : H≤2^128 := by rw [hh];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0<H := by rw [hh];positivity
  have bx : 2^u≤2^256 := Nat.pow_le_pow_right (by decide) le
  have ph := Nat.le_mul_of_pos_right p hp
  have uh := Nat.mul_le_mul_left p hd
  have ht : H*T≤p*H := by rw [mul_comm];exact Nat.mul_le_mul_right _ td
  have dx : C*T^2≤4*(p*2^(140-v)) := by
    rw [slack]
    calc
      _ ≤ 2^(2+(370+(140-v))) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [pow_add 2 2,pow_add 2 370]
        exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ large)
  rw [mul_assoc 2 C,mul_assoc 8 p b,mul_assoc 8 p a] at eq
  have et : E≤2*(H*T) ∧ F≤2*(H*T) := by
    rw [mul_assoc 2 H] at sg
    omega
  constructor
  · apply lt_of_lt_of_le _ hd
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    clear sg uh
    rcases zero with ha|hb
    · rw [ha,mul_zero];omega
    rw [hb,mul_zero] at eq
    have bound := add_lt_add_of_lt_of_le qx (et.1.trans (Nat.mul_le_mul_left _ ht))
    rw [←add_mul,show (6:ℕ)+2=8 by decide] at bound
    rw [mul_zero,add_zero] at eq
    rw [eq] at bound
    exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left _ _).trans_lt bound)
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [mul_add]
  rcases zero with ha|hb
  · rw [ha,mul_zero] at eq
    omega
  rw [hb,mul_zero]
  omega

#print axioms tth_index

end FiveSeedForest
