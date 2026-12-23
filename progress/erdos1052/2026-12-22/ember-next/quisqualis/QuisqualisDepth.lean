import QuisqualisWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 12500000 in
theorem qis_check19 : qisWalk 40755 48 0=false := by decide +kernel

set_option maxHeartbeats 12500000 in
theorem qis_check29 : qisWalk 1181895 53 0=false := by decide +kernel

#print axioms qis_check19
#print axioms qis_check29

end FiveSeedForest
