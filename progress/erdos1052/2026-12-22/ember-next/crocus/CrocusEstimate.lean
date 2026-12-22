import CrocusNormalize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}
variable {q : ℤ}

theorem crocus_estimate (base : CrocusBase j l c L D q C)
    (bound : |W|≤2^p) (tiny : |T|≤2^(a+p)) (le : a≤L)
    (hh : |2^b*H|≤2^(L+p+3)) (hy : 2^b*Y=2^l*T^2+W*q*T+W^2*C) :
    2^b*|Y|≤2^(2*a+(c+2*p+6)) ∧
    2^b*|(2*2^l*T+W*q)*H+Y|≤2^(L+a+(c+2*p+6)) := by
  have m : |(2:ℤ)^l|≤2^c := by rw [abs_of_pos (by positivity)];exact crocus_pow base.left
  have ww := crocus_prod bound bound
  have tt := crocus_prod tiny tiny
  rw [←sq] at ww tt
  have wq := crocus_prod bound base.small
  have sy := crocus_sum (crocus_sum (crocus_prod m tt) (crocus_prod wq tiny))
    (crocus_prod ww base.right)
  rw [←hy,abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^b)] at sy
  have y : 2^b*|Y|≤2^(2*a+c+2*p+2) := sy.trans (crocus_pow (by omega))
  have x := crocus_sum (crocus_prod (crocus_prod (show |(2:ℤ)|≤2^1 by decide) m) tiny) wq
  have z := crocus_prod x hh
  rw [mul_left_comm _ (2^b:ℤ),abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^b)] at z
  exact ⟨y.trans (crocus_pow (by omega)),(crocus_add z y).trans (crocus_pow (by omega))⟩

theorem crocus_dominates (base : CrocusBase j l c L D q C)
    (pos : 1≤W) (eq : W*D=2^b*H+T) (hp : 0≤H) (dl : |Δ|<2^L) :
    |Δ|<2*2^l*T+W*q+4*2^(l+b)*H := by
  have dp : 0<D := lt_of_lt_of_le (by positivity) base.low
  have le := le_mul_of_one_le_left dp.le pos
  have twice := le_mul_of_one_le_left (dp.le.trans le)
    (show (1:ℤ)≤2*2^l by have := pow_pos (by decide : (0:ℤ)<2) l;omega)
  have add := mul_nonneg (show 0≤W by omega) base.qp
  have tail : 0≤2*2^l*2^b*H := by positivity
  rw [pow_add]
  apply (dl.trans_le base.low).trans_le
  apply (le.trans twice).trans
  rw [eq]
  linarith only [tail,add]

#print axioms crocus_estimate
#print axioms crocus_dominates

end FiveSeedForest
