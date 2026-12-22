import ZinniaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zinnia_arithmetic (range : YarrowRange e j h u s)
    (step : b=a+v) (lo : b<u+2*a+2) (high : min j (u+2*b)<u+(j-h)+a+3)
    (wide : u+2*b<j)
    (yval : Y=u+2*a+2-b) (zval : V=j-h+a+3-2*b)
    (bounds : (min (u+b) (j-u-2*b)≤max (2*Y) (2*u+V)+1 ∧
      u+b≤max (max (2*Y) (2*u+V)+1) (j-u-2*b+3*u-2)) ∨
      u+b≤max (Y+V) (2*u)+3) :
    20*v≤e+14*u+s+4 := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := range
  rw [min_eq_right wide.le] at high
  rcases bounds with ⟨first,second⟩|same
  · rcases le_total (2*Y) (2*u+V) with l|r
    · rw [max_eq_right l] at first second
      omega
    · rw [max_eq_left r] at first second
      omega
  omega

#print axioms zinnia_arithmetic

end FiveSeedForest
