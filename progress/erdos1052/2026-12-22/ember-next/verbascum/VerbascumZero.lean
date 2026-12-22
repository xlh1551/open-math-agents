import VerbascumEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P : ℕ}

theorem vb_zero (H : Urena Y X w q P M E)
    (lo : X≤Y) (run : 2^b*(Y-X)≤X) (bot : 2^w<(q-2^w)^2) :
    2*b≤w+2 := by
  by_cases bp : b=0
  · omega
  have len : 2≤2^b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤b)
  have small := (Nat.mul_le_mul_right (Y-X) len).trans run
  have sc : (2^0)^2*2^w=1*1^2*2^w := by simp
  obtain ⟨_,lim⟩ := urena_run H (by omega : 0≤w+4) (by decide : 0<1) (by decide)
    (by decide : 5≤8) sc (by simpa using lo) (b:=b) (by simpa using run)
    (by simp only [pow_zero,one_mul,mul_one];omega)
  simp only [zero_add,one_mul,mul_one] at lim
  by_contra! no
  have more := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+3≤b*2)
  rw [pow_add,pow_mul] at more
  have bound := Nat.mul_le_mul more bot.le
  nlinarith only [Nat.pow_le_pow_left lim 2,bound,show 0<(2^w)^2 by positivity]

theorem vb_cut (_pos : 0<z) (high : 2^(a+b)*z≤4*2^w)
    (gap : 8*2^w<2^L*z^2) : 2*(a+b)≤w+L := by
  by_contra! no
  have large := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+L+1≤(a+b)*2)
  rw [pow_succ,pow_add,pow_mul] at large
  have low := Nat.mul_le_mul_right (z^2) large
  have gt := Nat.mul_lt_mul_of_pos_left gap (by positivity : 0<2*2^w)
  nlinarith only [low,gt,Nat.pow_le_pow_left high 2]

#print axioms vb_zero
#print axioms vb_cut

end FiveSeedForest
