import FreesiaTableB

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem freesia_row20 : ∀ i : Fin 361, freesiaCheck 20 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row21 : ∀ i : Fin 361, freesiaCheck 21 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row22 : ∀ i : Fin 361, freesiaCheck 22 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row23 : ∀ i : Fin 361, freesiaCheck 23 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row24 : ∀ i : Fin 361, freesiaCheck 24 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row25 : ∀ i : Fin 361, freesiaCheck 25 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row26 : ∀ i : Fin 361, freesiaCheck 26 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row27 : ∀ i : Fin 361, freesiaCheck 27 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row28 : ∀ i : Fin 361, freesiaCheck 28 ((i.val:ℤ)-180)=true := by
  decide +kernel

#print axioms freesia_row20
#print axioms freesia_row21
#print axioms freesia_row22
#print axioms freesia_row23
#print axioms freesia_row24
#print axioms freesia_row25
#print axioms freesia_row26
#print axioms freesia_row27
#print axioms freesia_row28

end FiveSeedForest
