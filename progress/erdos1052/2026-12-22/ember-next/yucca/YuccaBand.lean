import YuccaHigh

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yucca_39 : yuccaCheck 39 21=true := by decide +kernel

theorem yucca_41 : yuccaCheck 41 22=true := by decide +kernel

theorem yucca_43 : yuccaCheck 43 23=true := by decide +kernel

theorem yucca_45 : yuccaCheck 45 24=true := by decide +kernel

theorem yucca_47a : yuccaRun 47 25 21 1 16=true := by decide +kernel

theorem yucca_47b : yuccaRun 47 25 18 121 128=true := by decide +kernel

theorem yucca_47 : yuccaCheck 47 25=true := by
  change yuccaRun 47 25 (21+1) 1 8=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_47a,yucca_47b⟩

theorem yucca_49aa : yuccaRun 49 26 21 1 32=true := by decide +kernel

theorem yucca_49ab : yuccaRun 49 26 18 241 256=true := by decide +kernel

theorem yucca_49a : yuccaRun 49 26 22 1 16=true := by
  change yuccaRun 49 26 (21+1) 1 16=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_49aa,yucca_49ab⟩

theorem yucca_49b : yuccaRun 49 26 19 121 128=true := by decide +kernel

theorem yucca_49 : yuccaCheck 49 26=true := by
  change yuccaRun 49 26 (22+1) 1 8=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_49a,yucca_49b⟩

theorem yucca_51aaa : yuccaRun 51 27 21 1 64=true := by decide +kernel

theorem yucca_51aab : yuccaRun 51 27 18 481 512=true := by decide +kernel

theorem yucca_51aa : yuccaRun 51 27 22 1 32=true := by
  change yuccaRun 51 27 (21+1) 1 32=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_51aaa,yucca_51aab⟩

theorem yucca_51ab : yuccaRun 51 27 19 241 256=true := by decide +kernel

theorem yucca_51a : yuccaRun 51 27 23 1 16=true := by
  change yuccaRun 51 27 (22+1) 1 16=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_51aa,yucca_51ab⟩

theorem yucca_51b : yuccaRun 51 27 20 121 128=true := by decide +kernel

theorem yucca_51 : yuccaCheck 51 27=true := by
  change yuccaRun 51 27 (23+1) 1 8=true
  rw [yuccaRun,Bool.and_eq_true]
  exact ⟨yucca_51a,yucca_51b⟩

theorem yucca_band (lo : 39≤u) (hi : u≤51) (ou : u%2=1) :
    yuccaCheck u ((u+3)/2)=true := by
  rcases (show u=39 ∨ u=41 ∨ u=43 ∨ u=45 ∨ u=47 ∨ u=49 ∨ u=51 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact yucca_39
  · exact yucca_41
  · exact yucca_43
  · exact yucca_45
  · exact yucca_47
  · exact yucca_49
  · exact yucca_51

#print axioms yucca_39
#print axioms yucca_41
#print axioms yucca_43
#print axioms yucca_45
#print axioms yucca_47a
#print axioms yucca_47b
#print axioms yucca_47
#print axioms yucca_49aa
#print axioms yucca_49ab
#print axioms yucca_49a
#print axioms yucca_49b
#print axioms yucca_49
#print axioms yucca_51aaa
#print axioms yucca_51aab
#print axioms yucca_51aa
#print axioms yucca_51ab
#print axioms yucca_51a
#print axioms yucca_51b
#print axioms yucca_51
#print axioms yucca_band

end FiveSeedForest
