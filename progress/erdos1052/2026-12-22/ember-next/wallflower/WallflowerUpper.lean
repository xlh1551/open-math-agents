import WallflowerMiddle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 24000000

theorem wall_check_34 : wallCheck 34=true := by decide +kernel
theorem wall_check_36 : wallCheck 36=true := by decide +kernel

#print axioms wall_check_34
#print axioms wall_check_36

end FiveSeedForest
