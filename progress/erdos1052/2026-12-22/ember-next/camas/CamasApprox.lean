import CamasPairs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {X U V q W C D N B : ℤ}

theorem cm_residue (scale : k=a+L) (h : a≤L) (dv : (2:ℤ)^a ∣ V)
    (rep : (2:ℤ)^L ∣ X-(U+V)) (cut : (2:ℤ)^k ∣ V^2-N) (l : ℕ) (W q C : ℤ) :
    (2:ℤ)^k ∣ 2^l*X^2+W*q*X+W^2*C-
      (2^l*N+2^l*U*(2*X-U)+(W*q*X+W^2*C)) := by
  have low : (2:ℤ)^a ∣ X-U+V := by
    have extra := dvd_add dv dv
    have lo := (pow_dvd_pow (2:ℤ) h).trans rep
    convert dvd_add lo extra using 1 <;> try rfl
    ring
  have sub := mul_dvd_mul low rep
  rw [←pow_add,←scale] at sub
  convert dvd_mul_of_dvd_right (dvd_add sub cut) ((2:ℤ)^l) using 1 <;> try rfl
  ring

theorem cm_small (base : CrocusBase j l c L D q C)
    (scale : k=a+L) (lo : 2*T≤a) (high : a+T≤L) (budget : c+2*s+2*p+8≤R)
    (wb : |W|≤2^p) (sizeB : |B|≤2^(a+T+s+1+p))
    (ux : |U|≤2^(a-2*T+p+s+2)) (nx : |N|≤2^(k-2*T+2*s+2*p+2)) :
    |2^l*N+2^l*U*(2*(W*D-B)-U)+(W*q*(W*D-B)+W^2*C)|≤2^(k-2*T+R+1) := by
  have ll := base.left
  have pd : 0<D := lt_of_lt_of_le (by positivity) base.low
  have bd : |D|≤2^(L+2) := by rw [abs_of_pos pd];exact base.cap
  have neg := sizeB
  rw [←abs_neg B] at neg
  have bx : |W*D-B|≤2^(L+s+p+3) := by
    rw [sub_eq_add_neg]
    exact (crocus_sum (crocus_prod wb bd) neg).trans (crocus_pow (by omega))
  have ux' := ux
  rw [←abs_neg U] at ux'
  have bx' : |2*(W*D-B)-U|≤2^(L+s+p+5) := by
    rw [sub_eq_add_neg]
    exact (crocus_sum (crocus_prod (by decide : |(2:ℤ)|≤2^1) bx) ux').trans
      (crocus_pow (by omega))
  have pow : |(2:ℤ)^l|≤2^l := (abs_of_pos (by positivity)).le
  have lhs := crocus_sum (crocus_prod pow nx) (crocus_prod (crocus_prod pow ux) bx')
  have w2 := crocus_prod wb wb
  rw [←sq] at w2
  have rhs := crocus_sum (crocus_prod (crocus_prod wb base.small) bx) (crocus_prod w2 base.right)
  exact (crocus_sum lhs rhs).trans (crocus_pow (by omega))

#print axioms cm_residue
#print axioms cm_small

end FiveSeedForest
