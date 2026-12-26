import EricaWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 35000000

theorem erc_ten : ercTable 10 66 3=false := by decide +kernel

theorem erc_fourteen : ercTable 14 130 3=false := by decide +kernel

theorem erc_thirty_one : ercTable 31 59 7=false := by decide +kernel

#print axioms erc_ten
#print axioms erc_fourteen
#print axioms erc_thirty_one

end FiveSeedForest
