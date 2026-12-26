import EricaPrune

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 65000000

theorem erc_even : ercTree 0 122 0 0 0 0=false := by decide +kernel

theorem erc_odd : ercTree 1 122 0 0 0 0=false := by decide +kernel

#print axioms erc_even
#print axioms erc_odd

end FiveSeedForest
