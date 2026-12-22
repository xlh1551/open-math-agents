import WaterlilyData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem waterlily_even (legal : Ivy z) (cut : z/2^i=x) (even : x%2=0) :
    x%15=0 := by
  have hl := ixora_zero legal (i:=i) (by rw [cut];exact even)
  rw [cut] at hl
  exact nerine_fifteen hl

theorem waterlily_phase (H : Waterlily d j h m q) (v : ℕ) :
    2^h*2^v ≡ 2*2^v [MOD 15] := by
  have eq : 2^h ≡ 2 [MOD 15] := by rw [Nat.ModEq,nerine_cycle,H.phase];rfl
  exact eq.mul_right _

#print axioms waterlily_even
#print axioms waterlily_phase

end FiveSeedForest
