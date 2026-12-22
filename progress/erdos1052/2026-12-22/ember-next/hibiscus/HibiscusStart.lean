import HibiscusGrid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 12000000

theorem hibiscus_start : hibiscusGrid 0 44=true := by decide +kernel

#print axioms hibiscus_start

end FiveSeedForest
