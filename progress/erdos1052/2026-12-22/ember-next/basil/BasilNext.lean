import BasilFirst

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

theorem basil_test20261 : basilReject 20261=true := by decide +kernel

theorem basil_test22961 : basilReject 22961=true := by decide +kernel

#print axioms basil_test20261
#print axioms basil_test22961

end FiveSeedForest
