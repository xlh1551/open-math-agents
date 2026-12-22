import WintergreenCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem winter_height (data : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let N := (forest (ordinary n S) d).card
    let j := bayWidth d
    let h := bayHeight d
    let g := e+4-4*h
    let u := elmDistance e (2*j)
    let r := j-h+2-N
    25*N^2≤12*e ∨ r%4≠1 ∨ 8*r^2+(u+g+100)*r+43*u+31*g<4*e+60 ∨ g*r^2≤e →
      4*h+Nat.log 2 e≤e+15 := by
  intro e N j h g u r cond
  by_contra! fail
  have lower := (daffodil_card data free fail).1
  obtain ⟨res,raw,upper⟩ := winter_count data free fail
  rcases cond with lo|wrong|short|hi
  · exact lower.not_ge lo
  · exact wrong res
  · exact raw.not_gt short
  · exact upper.not_ge hi

#print axioms winter_height

end FiveSeedForest
