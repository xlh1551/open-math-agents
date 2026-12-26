import UmbellulariaMiddle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 26000000

theorem umb_row_58 : umbRow 58=true := by decide +kernel
theorem umb_row_62 : umbRow 62=true := by decide +kernel
theorem umb_row_66 : umbRow 66=true := by decide +kernel

#print axioms umb_row_58
#print axioms umb_row_62
#print axioms umb_row_66

end FiveSeedForest
