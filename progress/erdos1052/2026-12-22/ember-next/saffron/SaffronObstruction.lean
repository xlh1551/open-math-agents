import SaffronSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem saffron_obstruction {β : ℤ}
    (pp : p.Prime) (oddp : p≠2) (odd : Odd R)
    (base : R*F+1=2^l) (dv : p∣R) (nof : ¬p∣F)
    (unit : ¬(p:ℤ)∣β) (bd : β.natAbs≤B) (md : (R:ℤ)*Y ≡ β [ZMOD (2:ℤ)^n])
    (avoid : ∀ j : ℕ, ¬p∣Y/2^j+1) : n<l*(p*(2*B)+1)*p := by
  by_contra! size
  obtain ⟨N,b,le,lt,no,rem⟩ := saffron_signed odd.pos dv unit bd md
  obtain ⟨G,link,ng,gl⟩ := saffron_extend pp base dv nof (2*B)
  obtain ⟨j,_,hit⟩ := saffron_collision pp oddp odd link dv ng no lt (by omega) (by omega) size rem
  exact avoid j hit

theorem saffron_bad {β : ℤ}
    (bad : PoppyBad e d) (pp : p.Prime) (oddp : p≠2) (small : p<2^bayHeight d-1)
    (odd : Odd R) (base : R*F+1=2^l) (dv : p∣R) (nof : ¬p∣F)
    (unit : ¬(p:ℤ)∣β) (bd : β.natAbs≤B)
    (md : (R:ℤ)*(((d-1)/2^i:ℕ):ℤ) ≡ β [ZMOD (2:ℤ)^n]) :
    n<l*(p*(2*B)+1)*p :=
  saffron_obstruction pp oddp odd base dv nof unit bd md (saffron_tail bad pp oddp small i)

#print axioms saffron_obstruction
#print axioms saffron_bad

end FiveSeedForest
