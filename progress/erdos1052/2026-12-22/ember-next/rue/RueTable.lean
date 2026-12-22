import RueWindows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_table : 682∉ivyWords 10 ∧ 819∉ivyWords 10 ∧ 877∉ivyWords 10 ∧
    910∉ivyWords 10 ∧ 930∉ivyWords 10 ∧ 945∉ivyWords 10 ∧ 955∉ivyWords 10 := by
  decide +kernel

#print axioms rue_table

end FiveSeedForest
