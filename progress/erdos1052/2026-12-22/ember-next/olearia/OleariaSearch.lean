import NemesiaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def oleList (N : ℕ) : Bool :=
  [73441,143648,152881,203401,231361,246016,287296,301088,
   401408,492032,516128,602176,802816,1032256,1048600,1175056,
   1223255,2298368,2350112,2446096,3254416,3701776,3936256,4177936,
   4817408,4892192,6422528,6508832,7403552,7872512,7900313,8258048,
   8355872,8384513].contains N

def oleHit (l w t k p n : ℕ) : Bool :=
  (k == t+6 && p == 2^k) ||
  (k == t+10 && n%2048 == 0 &&
    (oleList (n/2048) || (n/2048 == 261121 && t == 19 && w == 3 && l%12 == 1)))

def oleEnd (l w t k n : ℕ) : Bool :=
  cmsEnd l w t k n && nymSquare l t k n 17 && nymSquare l t k n 61 && nymSquare l t k n 331

def oleWalk (l w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, p, n => cmsNode l w t k p n && !(oleHit l w t k p n)
  | r+1, k, p, n =>
    (cmsNode l w t k p n && !(oleHit l w t k p n)) && ((decide (t≤k) && oleEnd l w t k n) ||
      [0,1].any fun i => [0,1].any fun b => oleWalk l w t r (k+1) (2*p+i) (2*n+b))

def oleStart (l k p : ℕ) : Bool :=
  decide (17≤k) && [1,3].any fun w => [0,1].any fun b =>
    oleWalk l w (k+1) 95 k p (p^2/2^(k+2)+b)

def oleHigh (l k p : ℕ) : Bool :=
  endiveDigit (endiveDiff (2^(k+1)) (p+1)) && nymHigh l k p

def oleTree (l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,k,p => oleHigh l k p && oleStart l k p
  | s+1,k,p => oleHigh l k p && (oleStart l k p ||
      [0,1].any fun i => oleTree l s (k+1) (2*p+i))

def oleAll (l : ℕ) : Bool :=
  (List.range 4).all fun i => !(oleTree l 21 2 (4+i))

set_option maxHeartbeats 48000000

theorem ole_search_1 : oleAll 1=true := by decide +kernel
theorem ole_search_13 : oleAll 13=true := by decide +kernel
theorem ole_search_17 : oleAll 17=true := by decide +kernel
theorem ole_search_29 : oleAll 29=true := by decide +kernel
theorem ole_search_37 : oleAll 37=true := by decide +kernel
theorem ole_search_41 : oleAll 41=true := by decide +kernel
theorem ole_search_49 : oleAll 49=true := by decide +kernel
theorem ole_search_53 : oleAll 53=true := by decide +kernel

#print axioms ole_search_1
#print axioms ole_search_13
#print axioms ole_search_17
#print axioms ole_search_29
#print axioms ole_search_37
#print axioms ole_search_41
#print axioms ole_search_49
#print axioms ole_search_53

end FiveSeedForest
