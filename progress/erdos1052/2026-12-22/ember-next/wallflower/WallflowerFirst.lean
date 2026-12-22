import WallflowerSound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 24000000

theorem wall_check_10 : wallCheck 10=true := by decide +kernel
theorem wall_check_12 : wallCheck 12=true := by decide +kernel
theorem wall_check_14 : wallCheck 14=true := by decide +kernel
theorem wall_check_16 : wallCheck 16=true := by decide +kernel
theorem wall_check_18 : wallCheck 18=true := by decide +kernel
theorem wall_check_20 : wallCheck 20=true := by decide +kernel
theorem wall_check_22 : wallCheck 22=true := by decide +kernel
theorem wall_check_24 : wallCheck 24=true := by decide +kernel

#print axioms wall_check_10
#print axioms wall_check_12
#print axioms wall_check_14
#print axioms wall_check_16
#print axioms wall_check_18
#print axioms wall_check_20
#print axioms wall_check_22
#print axioms wall_check_24

end FiveSeedForest
