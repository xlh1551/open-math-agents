import FothergillaBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def fotNode (l r i X Z : ℕ) : Bool :=
  (i != 1 || X == 1) && decide (31*X<32*(Z+1)) && decide (32*Z≤31*(X+1)) &&
  endiveDigit ((2^i-1-X)%15) && endiveDigit (Z%15) &&
  ((Z+1)%11 != 0) && ((Z+1)%13 != 0) &&
  nymHigh l (4+r+i) (31*2^(r+i)+X)

def fotEnd (r i Z : ℕ) : Bool :=
  (4+r+i)%12 == 9 && Z%8 == 0 && decide (2≤Z%7)

def fotTarget (l r : ℕ) : Bool :=
  (l == 1 && r == 0) || (l == 13 && r == 24)

def fotWalk (l r j : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,X,Z => !fotNode l r i X Z ||
      (fotTarget l r && X/2^(i-j) == 2^j-1)
  | s+1,i,X,Z => !fotNode l r i X Z || (!fotEnd r i Z &&
      [0,1].all fun a => [0,1].all fun c =>
        fotWalk l r j s (i+1) (2*X+a) (2*Z+c))

set_option maxHeartbeats 30000000

theorem fot_short : [1,13,37].all (fun l => (List.range 15).all
    (fun a => fotWalk l (4*a) 49 52 0 0 0))=true := by decide +kernel

theorem fot_long : fotWalk 1 0 297 298 0 0 0=true := by decide +kernel

#print axioms fot_short
#print axioms fot_long

end FiveSeedForest
