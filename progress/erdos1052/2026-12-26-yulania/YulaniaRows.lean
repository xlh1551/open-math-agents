import YulaniaSearch

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem yul_search_1 : yulAll 1=true := by decide +kernel
theorem yul_search_17 : yulAll 17=true := by decide +kernel
theorem yul_search_29 : yulAll 29=true := by decide +kernel
theorem yul_search_41 : yulAll 41=true := by decide +kernel
theorem yul_search_49 : yulAll 49=true := by decide +kernel
theorem yul_search_53 : yulAll 53=true := by decide +kernel

#print axioms yul_search_1
#print axioms yul_search_17
#print axioms yul_search_29
#print axioms yul_search_41
#print axioms yul_search_49
#print axioms yul_search_53

end FiveSeedForest
