import WintergreenHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}
variable {q : ℤ}

theorem xer_estimate (base : CrocusBase j l c L D q C)
    (bound : |W|≤2^p) (tiny : |T|≤2^(a+p)) (le : a≤L) (past : c≤a)
    (hh : |2^b*H|≤2^(L+p+3)) (hy : 2^b*Y=2^l*T^2+W*q*T+W^2*C) :
    2^b*|Y|≤2^(2*a+(l+2*p+6)) ∧
    2^b*|(2*2^l*T+W*q)*H+Y|≤2^(L+a+(l+2*p+6)) := by
  have m : |(2:ℤ)^l|≤2^l := by rw [abs_of_pos (by positivity)]
  have ww := crocus_prod bound bound
  have tt := crocus_prod tiny tiny
  rw [←sq] at ww tt
  have wq := crocus_prod bound base.small
  have sy := crocus_sum (crocus_sum (crocus_prod m tt) (crocus_prod wq tiny))
    (crocus_prod ww base.right)
  rw [←hy,abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^b)] at sy
  have y : 2^b*|Y|≤2^(2*a+l+2*p+2) := sy.trans (crocus_pow (by omega))
  have x := crocus_sum (crocus_prod (crocus_prod (show |(2:ℤ)|≤2^1 by decide) m) tiny) wq
  have z := crocus_prod x hh
  rw [mul_left_comm _ (2^b:ℤ),abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^b)] at z
  exact ⟨y.trans (crocus_pow (by omega)),(crocus_add z y).trans (crocus_pow (by omega))⟩

#print axioms xer_estimate

end FiveSeedForest
