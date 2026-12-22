import KaleNorth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kale_chunk2 : ∀ i : Fin 32, ∀ a b : Bool, kaleRow (320+i.val) a b = false := by
  decide +kernel

theorem kale_chunk3 : ∀ i : Fin 32, ∀ a b : Bool, kaleRow (352+i.val) a b = false := by
  decide +kernel

#print axioms kale_chunk2
#print axioms kale_chunk3

end FiveSeedForest
