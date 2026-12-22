import FreesiaTableA

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem freesia_row10 : ∀ i : Fin 361, freesiaCheck 10 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row11 : ∀ i : Fin 361, freesiaCheck 11 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row12 : ∀ i : Fin 361, freesiaCheck 12 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row13 : ∀ i : Fin 361, freesiaCheck 13 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row14 : ∀ i : Fin 361, freesiaCheck 14 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row15 : ∀ i : Fin 361, freesiaCheck 15 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row16 : ∀ i : Fin 361, freesiaCheck 16 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row17 : ∀ i : Fin 361, freesiaCheck 17 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row18 : ∀ i : Fin 361, freesiaCheck 18 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row19 : ∀ i : Fin 361, freesiaCheck 19 ((i.val:ℤ)-180)=true := by
  decide +kernel

#print axioms freesia_row10
#print axioms freesia_row11
#print axioms freesia_row12
#print axioms freesia_row13
#print axioms freesia_row14
#print axioms freesia_row15
#print axioms freesia_row16
#print axioms freesia_row17
#print axioms freesia_row18
#print axioms freesia_row19

end FiveSeedForest
