import WaterlilyTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem waterlily_sweet (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q) :
    Waterlily d (bayWidth d) (bayHeight d) m q := by
  have := H.grade
  have := H.scale
  exact waterlily_data (C:=1) (u:=u) bad (Or.inl ⟨rfl,H.lower⟩) (by omega) H.upper

theorem waterlily_upper (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u t m q) :
    Waterlily d (bayWidth d) (bayHeight d) m q := by
  have := H.high.split
  have := H.high.lt
  have := H.hu
  have := H.scale
  exact waterlily_data (C:=2^u) (u:=u) bad (Or.inr ⟨rfl,f,x,H.hu,H.high⟩) (by omega) H.top

theorem waterlily_lower_square (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q) : 2^m<(2^m-q)^2 := by
  have data := waterlily_sweet bad H
  exact lt_of_not_ge (fun h => waterlily_lower_phase H
    (by have := data.phase;omega) (waterlily_residue data h))

theorem waterlily_upper_square (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u t m q) : 2^m<(2^m-q)^2 :=
  lt_of_not_ge (fun h => waterlily_upper_phase H (waterlily_residue (waterlily_upper bad H) h))

#print axioms waterlily_sweet
#print axioms waterlily_upper
#print axioms waterlily_lower_square
#print axioms waterlily_upper_square

end FiveSeedForest
