import MalvaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def nemList (N : ℕ) : Bool :=
  [15376,30752,25088,50176,65041].contains N

def nemHit (t k p n : ℕ) : Bool :=
  (k == t+6 && p == 2^k) ||
  (k == t+10 && n%2048 == 0 && nemList (n/2048))

def nemWalk (l w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, p, n => cmsNode l w t k p n && !(nemHit t k p n)
  | r+1, k, p, n =>
    (cmsNode l w t k p n && !(nemHit t k p n)) && ((decide (t≤k) && cmsEnd l w t k n) ||
      [0,1].any fun i => [0,1].any fun b => nemWalk l w t r (k+1) (2*p+i) (2*n+b))

def nemAll (w t : ℕ) : Bool :=
  (List.range 15).all fun b => (List.range 4).all fun i =>
    (List.range 4).all fun n => !(nemWalk (4*b+1) w t 71 2 (4+i) n)

set_option maxHeartbeats 20000000

theorem nem_search_15_1 : nemAll 1 15=true := by decide +kernel
theorem nem_search_15_3 : nemAll 3 15=true := by decide +kernel
theorem nem_search_16_1 : nemAll 1 16=true := by decide +kernel
theorem nem_search_16_3 : nemAll 3 16=true := by decide +kernel
theorem nem_search_17_1 : nemAll 1 17=true := by decide +kernel
theorem nem_search_17_3 : nemAll 3 17=true := by decide +kernel

#print axioms nem_search_15_1
#print axioms nem_search_15_3
#print axioms nem_search_16_1
#print axioms nem_search_16_3
#print axioms nem_search_17_1
#print axioms nem_search_17_3

end FiveSeedForest
