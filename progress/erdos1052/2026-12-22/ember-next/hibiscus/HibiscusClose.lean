import HibiscusEarly

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_close (qp : 0<q) (low : 7≤D) (res : D%8=7)
    (bp : 32768≤B) (disc : q^2≤4*B) (_floor : 2*B<q^2)
    (eq : D^2+Y=q*2^w) (yn : q*D+1=B*Y) (near : (2^w)^2≤B) : False := by
  have yp : 0<Y := by by_contra! no;rw [show Y=0 by omega,mul_zero] at yn;omega
  have le : D^2<q*2^w := by omega
  have dsmall : D^2<2*B := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    have p := Nat.pow_lt_pow_left le (by decide : (2:ℕ)≠0)
    rw [mul_pow] at p
    nlinarith only [p,Nat.mul_le_mul disc near]
  have ysmall : Y≤3 := by
    have lt : q*D<3*B := by
      apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
      rw [mul_pow,mul_pow]
      nlinarith only [Nat.mul_le_mul disc dsmall.le,show 0<B^2 from pow_pos (by omega : 0<B) 2]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<B)
    omega
  have wsmall : w≤2 := by
    by_contra! no
    have dv : 8∣q*2^w := dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3≤w)) q
    have md : D^2%8=1 := by rw [Nat.pow_mod,res]
    omega
  have tiny : D^2<4*q := by
    have := Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide : 0<2) wsmall)
    omega
  have bh : B≤2*(q*D) := by
    have := Nat.le_mul_of_pos_right B yp
    have : 0<q*D := Nat.mul_pos qp (by omega)
    omega
  have bq : B<64*q := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le B)
    nlinarith only [Nat.pow_le_pow_left bh 2,
      Nat.mul_lt_mul_of_pos_left tiny (by positivity : 0<q^2),Nat.mul_le_mul_right q disc]
  have sm : q<256 := by
    apply lt_of_mul_lt_mul_left _ qp.le
    nlinarith only [bq,disc]
  have := Nat.pow_lt_pow_left sm (by decide : (2:ℕ)≠0)
  omega

#print axioms hibiscus_close

end FiveSeedForest
