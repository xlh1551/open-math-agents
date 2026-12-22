import ElderSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def elderCheck (t : ℕ) (r : ℤ) : Bool :=
  let B := 2^(2*t-1)
  let q := B+((1-(2:ℤ)^t*r)^2).toNat
  q == 1+B || dillTail 1 B q 56 1 1

theorem elder_row1 : ∀ i : Fin 361, elderCheck 1 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row2 : ∀ i : Fin 361, elderCheck 2 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row3 : ∀ i : Fin 361, elderCheck 3 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row4 : ∀ i : Fin 361, elderCheck 4 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row5 : ∀ i : Fin 361, elderCheck 5 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row6 : ∀ i : Fin 361, elderCheck 6 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row7 : ∀ i : Fin 361, elderCheck 7 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row8 : ∀ i : Fin 361, elderCheck 8 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row9 : ∀ i : Fin 361, elderCheck 9 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row10 : ∀ i : Fin 361, elderCheck 10 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row11 : ∀ i : Fin 361, elderCheck 11 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row12 : ∀ i : Fin 361, elderCheck 12 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row13 : ∀ i : Fin 361, elderCheck 13 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row14 : ∀ i : Fin 361, elderCheck 14 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row15 : ∀ i : Fin 361, elderCheck 15 ((i.val:ℤ)-180) = true := by
  decide +kernel

theorem elder_row16 : ∀ i : Fin 361, elderCheck 16 ((i.val:ℤ)-180) = true := by
  decide +kernel

#print axioms elder_row1
#print axioms elder_row2
#print axioms elder_row3
#print axioms elder_row4
#print axioms elder_row5
#print axioms elder_row6
#print axioms elder_row7
#print axioms elder_row8
#print axioms elder_row9
#print axioms elder_row10
#print axioms elder_row11
#print axioms elder_row12
#print axioms elder_row13
#print axioms elder_row14
#print axioms elder_row15
#print axioms elder_row16

end FiveSeedForest
