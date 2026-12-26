import UmbellulariaTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 26000000

theorem umb_row_46 : umbRow 46=true := by decide +kernel
theorem umb_row_50 : umbRow 50=true := by decide +kernel
theorem umb_row_54 : umbRow 54=true := by decide +kernel

#print axioms umb_row_46
#print axioms umb_row_50
#print axioms umb_row_54

end FiveSeedForest
