import FreesiaLong

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def freesiaCheck (v : ℕ) (r : ℤ) : Bool :=
  let B := 2^(2*v+1)
  let q := 1+2*(((2:ℤ)^v-r)^2).toNat
  q == B+1 || dillTail B 1 q 42 1 1

theorem freesia_row0 : ∀ i : Fin 361, freesiaCheck 0 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row1 : ∀ i : Fin 361, freesiaCheck 1 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row2 : ∀ i : Fin 361, freesiaCheck 2 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row3 : ∀ i : Fin 361, freesiaCheck 3 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row4 : ∀ i : Fin 361, freesiaCheck 4 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row5 : ∀ i : Fin 361, freesiaCheck 5 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row6 : ∀ i : Fin 361, freesiaCheck 6 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row7 : ∀ i : Fin 361, freesiaCheck 7 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row8 : ∀ i : Fin 361, freesiaCheck 8 ((i.val:ℤ)-180)=true := by
  decide +kernel

theorem freesia_row9 : ∀ i : Fin 361, freesiaCheck 9 ((i.val:ℤ)-180)=true := by
  decide +kernel

#print axioms freesia_row0
#print axioms freesia_row1
#print axioms freesia_row2
#print axioms freesia_row3
#print axioms freesia_row4
#print axioms freesia_row5
#print axioms freesia_row6
#print axioms freesia_row7
#print axioms freesia_row8
#print axioms freesia_row9

end FiveSeedForest
