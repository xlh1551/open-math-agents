import WallflowerUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 24000000

theorem wall_check_38 : wallCheck 38=true := by decide +kernel
theorem wall_check_40 : wallCheck 40=true := by decide +kernel

#print axioms wall_check_38
#print axioms wall_check_40

end FiveSeedForest
