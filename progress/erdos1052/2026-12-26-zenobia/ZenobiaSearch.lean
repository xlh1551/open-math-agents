import ZenobiaTest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def znbWalk (l w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,k,p,n => cmsNode l w t k p n && !(znbHit l w t k p n)
  | r+1,k,p,n =>
    (cmsNode l w t k p n && !(znbHit l w t k p n)) && ((decide (t≤k) && znbEnd l w t k n) ||
      [0,1].any fun i => [0,1].any fun b => znbWalk l w t r (k+1) (2*p+i) (2*n+b))

def znbStart (l k p : ℕ) : Bool :=
  decide (29≤k) &&
  decide (2^((k+1)/2)*p<(2^((k+1)/2+1)-1)*2^k) &&
  [1,3].any fun w => [0,1].any fun b => znbWalk l w (k+1) 61 k p (p^2/2^(k+2)+b)

def znbTree (l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,k,p => oleHigh l k p && znbStart l k p
  | s+1,k,p => oleHigh l k p && (znbStart l k p ||
      [0,1].any fun i => znbTree l s (k+1) (2*p+i))

def znbAll (l : ℕ) : Bool :=
  (List.range 4).all fun i => !(znbTree l 27 2 (4+i))

set_option maxHeartbeats 48000000

theorem znb_search_37 : znbAll 37=true := by decide +kernel
theorem znb_search_13 : znbAll 13=true := by decide +kernel
theorem znb_search_1 : znbAll 1=true := by decide +kernel
theorem znb_search_17 : znbAll 17=true := by decide +kernel
theorem znb_search_29 : znbAll 29=true := by decide +kernel
theorem znb_search_41 : znbAll 41=true := by decide +kernel
theorem znb_search_49 : znbAll 49=true := by decide +kernel
theorem znb_search_53 : znbAll 53=true := by decide +kernel

#print axioms znb_search_37
#print axioms znb_search_13
#print axioms znb_search_1
#print axioms znb_search_17
#print axioms znb_search_29
#print axioms znb_search_41
#print axioms znb_search_49
#print axioms znb_search_53

end FiveSeedForest
