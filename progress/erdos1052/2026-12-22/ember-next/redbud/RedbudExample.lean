import RedbudSequence

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem redbud_tight :
    (∀ i<2, (3:ℤ)^(i+1)∣3*1*ulmusCoeff 3 0 2 i) ∧
      ¬(3:ℤ)^3∣3*1*ulmusCoeff 3 0 2 2 ∧
      ¬(3:ℕ)^3∣(2^2-1)^2 ∧ (3:ℕ)^3∣(2^2-1)^3 := by
  constructor
  · intro i hi
    interval_cases i <;> norm_num [ulmusCoeff]
  norm_num [ulmusCoeff]

#print axioms redbud_tight

end FiveSeedForest
