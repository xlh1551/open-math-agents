import NerineMiddle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_wide (H : NettleUpper e d f x j h q)
    (band : LantanaBand d j (j-h) (2^j-d) k q) (ee : e%8=1)
    (oh : h%2=1) (scale : 2*k+4*h=e+(j-x)) (ht : 4*h≤e+1)
    (up : j-x≤e+4-4*h+2) : j-x+6≤e+4-4*h := by
  have split := H.split
  have lt := H.lt
  obtain ⟨lo,hi⟩ := lantana_bound band
  by_contra! bad
  rcases (show j-x=k ∨ j-x=k+1 ∨ (k+2≤j-x ∧ j-x≤k+3) by omega) with r|r|r
  · exact nerine_last H band ee r (by omega) (by omega) oh
  · exact nerine_middle H band ee r (by omega) (by omega)
  exact nerine_first H band.legal ee (by omega)
    (hi.trans (Nat.pow_le_pow_right (by decide) r.1))

#print axioms nerine_wide

end FiveSeedForest
