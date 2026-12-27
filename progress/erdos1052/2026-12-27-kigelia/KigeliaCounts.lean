import KigeliaTest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kgl_count24 : kglCount 1 0 0=2012 := by decide +kernel

theorem kgl_count26 : kglCount 3 0 0=1976 := by decide +kernel

theorem kgl_count28 : kglCount 6 0 1=1907 := by decide +kernel

theorem kgl_count32 : kglCount 24 0 6=1538 := by decide +kernel

theorem kgl_count34 : kglCount 48 0 12=1081 := by decide +kernel

theorem kgl_count36 : kglCount 96 0 24=521 := by decide +kernel

theorem kgl_count38 : kglCount 193 1 48=90 := by decide +kernel

theorem kgl_count40 : kglCount 386 12 96=2 := by decide +kernel

theorem kgl_last : ∀ i : Fin 2048,
    kglClear (2*i.val+1) 386 12 96=true ↔ 2*i.val+1=1359 ∨ 2*i.val+1=3071 := by
  decide +kernel

#print axioms kgl_count24
#print axioms kgl_count26
#print axioms kgl_count28
#print axioms kgl_count32
#print axioms kgl_count34
#print axioms kgl_count36
#print axioms kgl_count38
#print axioms kgl_count40
#print axioms kgl_last

end FiveSeedForest
