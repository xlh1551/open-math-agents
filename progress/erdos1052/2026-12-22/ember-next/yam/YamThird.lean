import YamSecond

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem yam_third (sum : N+z^2=8*W^2+4*W*z) (bv : B=2*W*N+z^3) :
    (16*W^3)^2*(W+z)+W*(20*W^2*z^4+z^6) =
      W*B^2+4*W^2*z^5 := by
  have s : (8*W^2)^2*(W+z)+W*z^4=N^2*W+8*W^2*z^3 := by
    nlinarith only [congrArg (fun x : ℕ => W*x^2) sum,congrArg (fun x : ℕ => W*z^2*x) sum]
  rw [bv]
  nlinarith only [congrArg (4*W^2*·) s,congrArg (4*W^2*z^3*·) sum]

#print axioms yam_third

end FiveSeedForest
