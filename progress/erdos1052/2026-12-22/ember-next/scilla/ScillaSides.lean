import ScillaAvoid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem scilla_lower (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q) (mp : 7≤m) :
    let U := 49*2^(m-2-4)
    q+U<16*(elmDistance q U)^2 := by
  have D := waterlily_sweet bad H
  have wm : m=m-2+2 := by omega
  obtain ⟨oq,phase⟩ := qm_lower H (by have := D.phase;omega) wm
  have sv := (scilla_seven (2^bayWidth d-d) u).1
  rw [H.lower.first] at sv
  exact scilla_gap D phase wm (by omega) oq (scilla_nonzero sv)

theorem scilla_upper (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u t m q) (mp : 7≤m) :
    let U := 49*2^(m-2-4)
    q+U<16*(elmDistance q U)^2 := by
  have wm : m=m-2+2 := by omega
  obtain ⟨oq,phase⟩ := qm_upper H wm
  have sv := (scilla_seven (2^bayWidth d-d) (bayWidth d-x)).2
  rw [H.high.first] at sv
  exact scilla_gap (waterlily_upper bad H) phase wm (by omega) oq (scilla_nonzero sv)

#print axioms scilla_lower
#print axioms scilla_upper

end FiveSeedForest
