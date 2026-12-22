import YuccaPrimeCase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yucca_37aaaaa : yuccaRun 37 29 21 1 256=true := by decide +kernel

theorem yucca_37aaaab : yuccaRun 37 29 18 1921 2048=true := by decide +kernel

theorem yucca_37aaaa : yuccaRun 37 29 22 1 128=true := by
  change yuccaRun 37 29 (21+1) 1 128=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_37aaaaa,yucca_37aaaab⟩

theorem yucca_37aaab : yuccaRun 37 29 19 961 1024=true := by decide +kernel

theorem yucca_37aaa : yuccaRun 37 29 23 1 64=true := by
  change yuccaRun 37 29 (22+1) 1 64=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_37aaaa,yucca_37aaab⟩

theorem yucca_37aab : yuccaRun 37 29 20 481 512=true := by decide +kernel

theorem yucca_37aa : yuccaRun 37 29 24 1 32=true := by
  change yuccaRun 37 29 (23+1) 1 32=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_37aaa,yucca_37aab⟩

theorem yucca_37ab : yuccaRun 37 29 21 241 256=true := by decide +kernel

theorem yucca_37a : yuccaRun 37 29 25 1 16=true := by
  change yuccaRun 37 29 (24+1) 1 16=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_37aa,yucca_37ab⟩

theorem yucca_37ba : yuccaRun 37 29 21 121 256=true := by decide +kernel

theorem yucca_37bb : yuccaRun 37 29 18 2041 2048=true := by decide +kernel

theorem yucca_37b : yuccaRun 37 29 22 121 128=true := by
  change yuccaRun 37 29 (21+1) 121 128=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_37ba,yucca_37bb⟩

theorem yucca_37 : yuccaCheck 37 29=true := by
  change yuccaRun 37 29 (25+1) 1 8=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_37a,yucca_37b⟩

theorem yucca_high : yuccaCheck 37 29=true := yucca_37

#print axioms yucca_37aaaaa
#print axioms yucca_37aaaab
#print axioms yucca_37aaaa
#print axioms yucca_37aaab
#print axioms yucca_37aaa
#print axioms yucca_37aab
#print axioms yucca_37aa
#print axioms yucca_37ab
#print axioms yucca_37a
#print axioms yucca_37ba
#print axioms yucca_37bb
#print axioms yucca_37b
#print axioms yucca_37
#print axioms yucca_high

end FiveSeedForest
