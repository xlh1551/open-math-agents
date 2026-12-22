import CassiaPointwise

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- Reject a prefix only on a failed congruence or after checking both children. -/
def dillTail (A C q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, a, b => (A*a^2+C)%b != (a*q)%b ||
      (dillTail A C q n a (2*b) && dillTail A C q n (a+15*b) (16*b))

def dillGuess (A C W a : ℕ) := (A*a+C*yuccaQ W a)%W

def dillTrial (A C W k a b : ℕ) : Bool :=
  let r := dillGuess A C W a
  (A*a^2+C)%W == (a*r)%W && (r == A+C || dillTail A C r k a b)

def dillRun (A C W k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => dillTrial A C W k a b
  | n+1, a, b => dillRun A C W k n a (2*b) &&
      dillRun A C W k (n-3) (a+15*b) (16*b)

def dillCheck (u w : ℕ) : Bool := dillRun 1 (2^u) (2^w) 54 (w-3) 1 8 &&
  dillRun (2^u) 1 (2^w) 54 (w-3) 1 8

theorem dill_check_first : dillCheck 1 13=true := by decide +kernel

#print axioms dill_check_first

end FiveSeedForest
