import YuccaTrial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yucca_sound (H : YuccaInput u w d q) (ok : yuccaCheck u w=true) : False := by
  obtain ⟨z,legal,eq⟩ := yucca_strip H.legal H.odd
  have room : 2^w∣8*2^(w-3) := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,Nat.add_sub_of_le H.wl]
  obtain ⟨a,md,hit⟩ := yucca_word ok room legal eq
  exact yucca_trial H md hit

theorem yucca_weaken (H : YuccaInput u w d q) (le : w≤v) (vu : v≤u) :
    YuccaInput u v d q :=
  ⟨H.wl.trans le,vu,H.odd,H.oq,H.legal,H.cap.trans_le
    (Nat.pow_le_pow_right (by decide) le),H.lo,H.main⟩

#print axioms yucca_sound
#print axioms yucca_weaken

end FiveSeedForest
