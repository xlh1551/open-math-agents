import EricaPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 55000000

theorem erc_left : ercWalk 35 0 7 0 52 0 0 0 0=false := by decide +kernel

theorem erc_right : ercWalk 35 7 0 7 52 0 0 0 0=false := by decide +kernel

theorem erc_thirty_five : ercTable 35 52 7=false := by
  rw [ercTable,erc_left,erc_right]
  rfl

#print axioms erc_left
#print axioms erc_right
#print axioms erc_thirty_five

end FiveSeedForest
