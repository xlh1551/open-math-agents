import YuccaSound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def yuccaWidth (u : ℕ) : ℕ := max ((u+3)/2) (u-8)

theorem yucca_first : ∀ i : Fin 15, yuccaCheck (2*i.val+3) (yuccaWidth (2*i.val+3))=true := by
  decide +kernel

#print axioms yucca_first

end FiveSeedForest
