import FennelLow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def fennelCut (a b N r : ℕ) : Bool :=
  let z := yuccaQ b a
  let y := (N+b-z)%b
  a*z%b == 1 && [0,1,3,7].all fun k => (y+b*k)%15 != r

def fennelRun (u w n N r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => fennelCut a b N r ||
      dillTail 1 (2^u) (n*2^w+a%2^w) 72 a b
  | l+1, a, b => fennelCut a b N r ||
      (fennelRun u w n N r l a (2*b) && fennelRun u w n N r (l-3) (a+15*b) (16*b))

def fennelRow (g t n : ℕ) : Bool :=
  let u := g+2-2*t
  let w := g-t-15
  fennelRun u w n (n/2^(17-t)) (fennelY t n 0) (w-3) 1 8

def fennelBlock (g : ℕ) : Bool :=
  (List.range ((g-25)/2-7)).all fun i =>
    (fennelAllowed (8+i)).all (fennelRow g (8+i))

theorem fennel_small : fennelBlock 49=true := by decide +kernel

#print axioms fennel_small

end FiveSeedForest
