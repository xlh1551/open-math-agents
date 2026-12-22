import BasilMiddle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 16000000
set_option exponentiation.threshold 200000
set_option maxRecDepth 20000

theorem basil_test24953 : basilReject 24953=true := by decide +kernel

theorem basil_test25841 : basilReject 25841=true := by decide +kernel

#print axioms basil_test24953
#print axioms basil_test25841

end FiveSeedForest
