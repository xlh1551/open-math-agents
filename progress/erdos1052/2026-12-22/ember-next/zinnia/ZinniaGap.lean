import ZinniaOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zinnia_secondary (H : Zinnia u i w q C X y z) :
    2^(i+1)≤y^2+q^2*z+4*2^u*z+(q^2+4*2^u)*q*2^w := by
  obtain ⟨_,_,r,ro,hr⟩ := zinnia_parity H
  have eq := zinnia_rewrite H
  have right : 4*2^i*q*y*2^w=2^(i+1)*(2*(q*y*2^w)) := by rw [pow_succ];ring
  rw [hr,right] at eq
  have ne : y^2+q^2*z+4*2^u*q*2^w≠4*2^u*z+q^3*2^w := by
    intro same
    rw [same] at eq
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(i+1)) (Nat.add_left_cancel eq)
    omega
  exact (zinnia_close eq ne).trans_eq (by ring)

theorem zinnia_primary (H : Zinnia u i w q C X y z)
    (ne : y^2+q^2*z≠4*2^u*z) :
    2^min i w≤y^2+(q^2+4*2^u)*z := by
  have ld := dvd_mul_of_dvd_left (pow_dvd_pow 2 (min_le_left i w)) z
  have rd := dvd_mul_of_dvd_right (pow_dvd_pow 2 (min_le_right i w)) q
  exact (zinnia_div_gap (zinnia_identity H) ne (dvd_mul_of_dvd_left ld _)
    (dvd_mul_of_dvd_left rd _)).trans_eq (by ring)

theorem zinnia_equal (H : Zinnia u i w q C X y z)
    (same : y^2+q^2*z=4*2^u*z) :
    2^i≤2*y*z+8*2^u*q := by
  obtain ⟨_,_,r,ro,hr⟩ := zinnia_parity H
  have eq := zinnia_identity H
  rw [same,hr] at eq
  have matchPow : 2^(i+1)*r=2^w*(q*X^2) := by
    rw [←mul_assoc,mul_comm (2^w)]
    exact Nat.add_left_cancel eq
  have odd : q*X^2%2=1 := by
    rw [sq,Nat.mul_mod,H.odd,Nat.mul_mod X,H.shifted]
  have wi := le_antisymm (zinnia_order_le ro matchPow) (zinnia_order_le odd matchPow.symm)
  have id := zinnia_rewrite H
  rw [same,wi,pow_succ] at id
  have relation : 2*y*z+8*2^u*q+2^i*z^2=2*q^3+2^i*(8*q*y) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i)
    nlinarith only [id]
  have lt : q^2<4*2^u := by
    have := Nat.mul_pos H.yp H.yp
    rw [←sq] at this
    exact Nat.lt_of_mul_lt_mul_right (show q^2*z<4*2^u*z by omega)
  have pos := H.yp
  have zp := H.zp
  have strict : 2*q^3<2*y*z+8*2^u*q := by
    nlinarith only [Nat.mul_le_mul_right q lt.le,Nat.mul_pos pos zp]
  have upper : z^2<8*q*y := by
    by_contra! no
    have := Nat.mul_le_mul_left (2^i) no
    omega
  have le := Nat.mul_le_mul_left (2^i) (show z^2+1≤8*q*y by omega)
  rw [mul_add,mul_one] at le
  omega

#print axioms zinnia_secondary
#print axioms zinnia_primary
#print axioms zinnia_equal

end FiveSeedForest
