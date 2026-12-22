import FoxgloveHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fox_row1 : ∀ i : Fin 331,
    elderCheck 1 ((i.val:ℤ)+181)=true ∧ elderCheck 1 (-((i.val:ℤ)+181))=true := by
  decide +kernel

theorem fox_row2 : ∀ i : Fin 331,
    elderCheck 2 ((i.val:ℤ)+181)=true ∧ elderCheck 2 (-((i.val:ℤ)+181))=true := by
  decide +kernel

theorem fox_row3 : ∀ i : Fin 331,
    elderCheck 3 ((i.val:ℤ)+181)=true ∧ elderCheck 3 (-((i.val:ℤ)+181))=true := by
  decide +kernel

theorem fox_row4 : ∀ i : Fin 331,
    elderCheck 4 ((i.val:ℤ)+181)=true ∧ elderCheck 4 (-((i.val:ℤ)+181))=true := by
  decide +kernel

theorem fox_row5 : ∀ i : Fin 331,
    elderCheck 5 ((i.val:ℤ)+181)=true ∧ elderCheck 5 (-((i.val:ℤ)+181))=true := by
  decide +kernel

theorem fox_row6 : ∀ i : Fin 331,
    elderCheck 6 ((i.val:ℤ)+181)=true ∧ elderCheck 6 (-((i.val:ℤ)+181))=true := by
  decide +kernel

theorem fox_row7 : ∀ i : Fin 331,
    elderCheck 7 ((i.val:ℤ)+181)=true ∧ elderCheck 7 (-((i.val:ℤ)+181))=true := by
  decide +kernel

theorem fox_row8 : ∀ i : Fin 331,
    elderCheck 8 ((i.val:ℤ)+181)=true ∧ elderCheck 8 (-((i.val:ℤ)+181))=true := by
  decide +kernel

theorem fox_row9 : ∀ i : Fin 331,
    elderCheck 9 ((i.val:ℤ)+181)=true ∧ elderCheck 9 (-((i.val:ℤ)+181))=true := by
  decide +kernel

#print axioms fox_row1
#print axioms fox_row2
#print axioms fox_row3
#print axioms fox_row4
#print axioms fox_row5
#print axioms fox_row6
#print axioms fox_row7
#print axioms fox_row8
#print axioms fox_row9

end FiveSeedForest
