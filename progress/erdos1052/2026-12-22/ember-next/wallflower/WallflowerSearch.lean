import WallflowerPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def wallInv (a : ℕ) : ℕ :=
  let W := 2^64
  yuccaQ W a * (1+(a-1)^16)%W

def wallTail (k z v I N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, b, x =>
    let M := min N (b+v);
    !(wallSafe k (2^b-x)) ||
    !(yuccaBits M (((z+1)^3-1+2^v*I*x^2)%2^M)) ||
    (decide (b+v<N) && wallTail k z v I N f (b+1) x &&
      wallTail k z v I N f (b+4) (x+2^b*15))

def wallTrial (k z : ℕ) : Bool :=
  let I := wallInv (z+1);
  !(wallSafe k (z+1)) || !(z%8 == 0) ||
    ((z+1)*I%2^64 == 1 && wallTail k z (verbenaV k z) I (min (2*k+8) 64) 65 4 15)

def wallWalk (k : ℕ) : ℕ → ℕ → Bool
  | 0, z => wallTrial k z
  | f+1, z => !(wallSafe k (z+1)) ||
    (wallWalk k f (2*z) && (decide (f<3) || wallWalk k (f-3) (16*z+15)))

def wallCheck (k : ℕ) := wallWalk k (k-4) 15

theorem wall_eight : wallCheck 8=true := by decide +kernel

#print axioms wall_eight

end FiveSeedForest
