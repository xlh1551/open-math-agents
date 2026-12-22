import YuccaCaps

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yucca_33a : yuccaRun 33 25 21 1 16=true := by decide +kernel

theorem yucca_33b : yuccaRun 33 25 18 121 128=true := by decide +kernel

theorem yucca_33 : yuccaCheck 33 25=true := by
  change yuccaRun 33 25 (21+1) 1 8=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_33a,yucca_33b⟩

theorem yucca_35aaa : yuccaRun 35 27 21 1 64=true := by decide +kernel

theorem yucca_35aab : yuccaRun 35 27 18 481 512=true := by decide +kernel

theorem yucca_35aa : yuccaRun 35 27 22 1 32=true := by
  change yuccaRun 35 27 (21+1) 1 32=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_35aaa,yucca_35aab⟩

theorem yucca_35ab : yuccaRun 35 27 19 241 256=true := by decide +kernel

theorem yucca_35a : yuccaRun 35 27 23 1 16=true := by
  change yuccaRun 35 27 (22+1) 1 16=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_35aa,yucca_35ab⟩

theorem yucca_35b : yuccaRun 35 27 20 121 128=true := by decide +kernel

theorem yucca_35 : yuccaCheck 35 27=true := by
  change yuccaRun 35 27 (23+1) 1 8=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_35a,yucca_35b⟩

theorem yucca_middle : yuccaCheck 33 25=true ∧ yuccaCheck 35 27=true :=
  ⟨yucca_33,yucca_35⟩

#print axioms yucca_33a
#print axioms yucca_33b
#print axioms yucca_33
#print axioms yucca_35aaa
#print axioms yucca_35aab
#print axioms yucca_35aa
#print axioms yucca_35ab
#print axioms yucca_35a
#print axioms yucca_35b
#print axioms yucca_35
#print axioms yucca_middle

end FiveSeedForest
