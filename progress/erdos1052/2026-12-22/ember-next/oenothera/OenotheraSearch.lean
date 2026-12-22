import NymphaeaFilters

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def oenNode (l w t a k p n : ℕ) : Bool :=
  jsnTest w t k p n && nymHigh l k p &&
  (k != a || p == 2^k) && (k != a+1 || p == 2^k+1)

def oenWalk (l w t a : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, p, n => oenNode l w t a k p n
  | r+1, k, p, n =>
    oenNode l w t a k p n && (nymEnd l w t k n ||
      [0,1].any fun i => [0,1].any fun b => oenWalk l w t a r (k+1) (2*p+i) (2*n+b))

def oenAll (w t a : ℕ) : Bool :=
  (List.range 15).all fun b => !(oenWalk (4*b+1) w t a 42 8 256 64)

theorem oen_three_eight : oenAll 3 3 8=true := by decide +kernel
theorem oen_three_twelve : oenAll 3 3 12=true := by decide +kernel
theorem oen_seven_eight : oenAll 3 7 8=true := by decide +kernel
theorem oen_seven_twelve : oenAll 3 7 12=true := by decide +kernel
theorem oen_eight_eight : oenAll 1 8 8=true := by decide +kernel
theorem oen_eight_twelve : oenAll 1 8 12=true := by decide +kernel

#print axioms oen_three_eight
#print axioms oen_three_twelve
#print axioms oen_seven_eight
#print axioms oen_seven_twelve
#print axioms oen_eight_eight
#print axioms oen_eight_twelve

end FiveSeedForest
