import CrocusStrip

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}
variable {q : ℤ}

theorem crocus_signed (base : CrocusBase j l c L D q C)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (tiny : |T|≤2^(a+p))
    (stop : a+v≤L) (dvd : (2:ℤ)^(a+v) ∣ W*D-T) :
    5*v≤L+6*(c+2*p+6)+2 := by
  by_contra! bad
  have width := base.width
  obtain ⟨b,H,lo,hi,oh,hp,eq,hh⟩ := crocus_shift base pos bound tiny (by omega) dvd
  obtain ⟨Y,hy,cut⟩ := crocus_normalize base odd oh (by omega) (by omega) eq
  obtain ⟨bq,bd⟩ := crocus_small base bound
  have lt := bd.trans_lt (pow_lt_pow_right₀ (by decide : (1:ℤ)<2)
    (by omega : c+2*p+3<L))
  have dom := crocus_dominates base pos eq hp lt
  obtain ⟨y,rest⟩ := crocus_estimate base bound tiny (by omega) hh hy
  exact bad.not_ge (crocus_bound cut dom (bq.trans (crocus_pow (by omega)))
    (bd.trans (crocus_pow (by omega))) y rest lo stop (by omega))

#print axioms crocus_signed

end FiveSeedForest
