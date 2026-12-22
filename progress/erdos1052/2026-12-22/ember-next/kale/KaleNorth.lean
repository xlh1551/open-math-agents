import KaleWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def kaleScan (neg : Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | len+1, x =>
    kaleWord 13 (if neg then (131072-x)%131072 else x%131072) || kaleScan neg len (x+1)

def kaleLo (n k i E : ℕ) := k*n^i/256^(i-1)-E
def kaleHi (n k i E : ℕ) := k*(n+1)^i/256^(i-1)+E

def kaleHit (neg : Bool) (n k i E : ℕ) :=
  let a := kaleLo n k i E
  kaleScan neg (kaleHi n k i E+1-a) a

def kaleRow (n : ℕ) (a b : Bool) :=
  kaleHit a n 1 2 2 && kaleHit b n 9 3 6 && kaleHit a n 11 4 18

theorem kale_chunk0 : ∀ i : Fin 32, ∀ a b : Bool, kaleRow (256+i.val) a b = false := by
  decide +kernel

theorem kale_chunk1 : ∀ i : Fin 32, ∀ a b : Bool, kaleRow (288+i.val) a b = false := by
  decide +kernel

#print axioms kale_chunk0
#print axioms kale_chunk1

end FiveSeedForest
