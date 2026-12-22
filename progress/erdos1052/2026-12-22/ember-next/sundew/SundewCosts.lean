import SundewData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sundew_costs (split : u=a+r) (scale : 2*m=u+g)
    (size : B=max (L+r) m) (le : a≤B+1)
    (xval : x=u+g+2*L+2-2*a) (time : w=min a r) (tv : t=u-2*w) :
    u=2*w+t ∧ 2*a+x=u+g+2*L+2 ∧ L≤x ∧ t≤x+g+2 ∧
    L+B+4-a+5≤x+8 ∧ a≤w+t := by
  omega

#print axioms sundew_costs

end FiveSeedForest
