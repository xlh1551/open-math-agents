import HeatherRational

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def heatherTest (Q : ℕ) : Bool :=
  Q == 1 || Q == 17 || Q == 257 || Q == 273 || Q == 4097 || Q == 4161 || Q == 4369 || Q == 4641 || Q == 4681 ||
  dillTail 0 1 Q 21 1 8

theorem heather_row0 : ∀ i : Fin 901, heatherTest (1+8*(0*901+i.val))=true := by
  decide +kernel

theorem heather_row1 : ∀ i : Fin 901, heatherTest (1+8*(1*901+i.val))=true := by
  decide +kernel

theorem heather_row2 : ∀ i : Fin 901, heatherTest (1+8*(2*901+i.val))=true := by
  decide +kernel

theorem heather_row3 : ∀ i : Fin 901, heatherTest (1+8*(3*901+i.val))=true := by
  decide +kernel

theorem heather_row4 : ∀ i : Fin 901, heatherTest (1+8*(4*901+i.val))=true := by
  decide +kernel

theorem heather_row5 : ∀ i : Fin 901, heatherTest (1+8*(5*901+i.val))=true := by
  decide +kernel

theorem heather_row6 : ∀ i : Fin 901, heatherTest (1+8*(6*901+i.val))=true := by
  decide +kernel

theorem heather_row7 : ∀ i : Fin 901, heatherTest (1+8*(7*901+i.val))=true := by
  decide +kernel

theorem heather_row8 : ∀ i : Fin 901, heatherTest (1+8*(8*901+i.val))=true := by
  decide +kernel

#print axioms heather_row0
#print axioms heather_row1
#print axioms heather_row2
#print axioms heather_row3
#print axioms heather_row4
#print axioms heather_row5
#print axioms heather_row6
#print axioms heather_row7
#print axioms heather_row8

end FiveSeedForest
