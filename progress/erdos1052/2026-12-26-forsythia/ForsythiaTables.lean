import ForsythiaWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 45000000

theorem frs_left : frsWalk 14 0 3 0 134 0 0 0 0=false := by decide +kernel

theorem frs_right : frsWalk 14 3 0 3 134 0 0 0 0=false := by decide +kernel

theorem frs_mixed : frsWalk 14 3 0 0 130 0 0 0 0=false := by decide +kernel

#print axioms frs_left
#print axioms frs_right
#print axioms frs_mixed

end FiveSeedForest
