import YarrowDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- Numerical constraints forced by failure of the height bound. -/
structure YarrowRange (e j h u s : ℕ) : Prop where
  split : e=2*j+u
  ha : h≤j
  fail : e+15<4*h+s
  low : 9≤u
  narrow : 32*u<e
  large : 2048≤e
  scale : 2048*(s-10)≤e
  log : 11≤s
  height : 4*h≤e+6

theorem yarrow_range (H : PeonyLower e d j h u q)
    (small : 2*q≤2^u) (partner : e≤4*2^u+q+4) (fail : e+15<4*h+s)
    (gap : u^2<(2*e-u)*(s-10)) (se : 2^s≤e) (height : 4*h≤e+6) :
    YarrowRange e j h u s := by
  obtain ⟨log,large,narrow⟩ := xyris_narrow gap se
  refine ⟨H.split,H.ha,fail,?_,narrow,large,(xyris_scale log).trans se,log,height⟩
  by_contra! no
  have := Nat.pow_le_pow_right (by decide : 0<2) (show u≤8 by omega)
  omega

theorem yarrow_cost (bounds : YarrowRange e j h u s) (step : b=a+v)
    (lo : b<u+2*a+2) (hi : min j (u+2*b)<u+(j-h)+a+3) (le : b≤j-h) :
    3*v≤j-h+u+3 ∧ 12*v+4≤e+2*u+s := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := bounds
  omega

#print axioms yarrow_range
#print axioms yarrow_cost

end FiveSeedForest
