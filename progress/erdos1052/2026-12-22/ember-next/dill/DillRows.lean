import DillCheck

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dill_u3 : dillCheck 3 14=true := by decide +kernel

theorem dill_u5 : dillCheck 5 15=true := by decide +kernel

theorem dill_u7 : dillCheck 7 16=true := by decide +kernel

theorem dill_u9 : dillCheck 9 17=true := by decide +kernel

theorem dill_u11 : dillCheck 11 18=true := by decide +kernel

theorem dill_u13 : dillCheck 13 19=true := by decide +kernel

theorem dill_u15 : dillCheck 15 20=true := by decide +kernel

theorem dill_u17 : dillCheck 17 21=true := by decide +kernel

theorem dill_u19 : dillCheck 19 22=true := by decide +kernel

theorem dill_u21 : dillCheck 21 23=true := by decide +kernel

theorem dill_u23 : dillCheck 23 24=true := by decide +kernel

theorem dill_u25 : dillCheck 25 25=true := by decide +kernel

#print axioms dill_u3
#print axioms dill_u5
#print axioms dill_u7
#print axioms dill_u9
#print axioms dill_u11
#print axioms dill_u13
#print axioms dill_u15
#print axioms dill_u17
#print axioms dill_u19
#print axioms dill_u21
#print axioms dill_u23
#print axioms dill_u25

end FiveSeedForest
