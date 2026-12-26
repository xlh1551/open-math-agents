import XanthocerasBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def yulList (N : ℕ) : Bool :=
  [16777240,16900321,18412681,18800896,38576521,38950081,39137536,
   39144160,51423241,51854401,52070656,58997761,59228416,63218401,
   65141041,66113161,66601921,66846976,33751328,35751968,36773888,
   37601792,75595808,77078528,78275072,102760448,104141312,104487968,
   118456832,118826528,125960192,126341408,130185248,132128768,133693952,
   134086688,67502656,71503936,71571601,73547776,151191616,154157056,
   205520896,208975936,237653056,252682816,260370496,264257536,268173376,
   268304401,268402696].contains N

def yulHit (l w t k p n : ℕ) : Bool :=
  (k == t+6 && p == 2^k) ||
  (k == t+10 && n%2048 == 0 &&
    (yulList (n/2048) ||
      ((n/2048 == 62980096 || n/2048 == 67092481) && t == 27 && w == 3 && l%12 == 1)))

def yulEnd (l w t k n : ℕ) : Bool :=
  oleEnd l w t k n && !(t == 27 && k == 29 && n == 528905288)

def yulWalk (l w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,k,p,n => cmsNode l w t k p n && !(yulHit l w t k p n)
  | r+1,k,p,n =>
    (cmsNode l w t k p n && !(yulHit l w t k p n)) && ((decide (t≤k) && yulEnd l w t k n) ||
      [0,1].any fun i => [0,1].any fun b => yulWalk l w t r (k+1) (2*p+i) (2*n+b))

def yulStart (l k p : ℕ) : Bool :=
  decide (26≤k) &&
  decide (2^((k+1)/2)*p<(2^((k+1)/2+1)-1)*2^k) &&
  [1,3].any fun w => [0,1].any fun b => yulWalk l w (k+1) 90 k p (p^2/2^(k+2)+b)

def yulTree (l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,k,p => oleHigh l k p && yulStart l k p
  | s+1,k,p => oleHigh l k p && (yulStart l k p ||
      [0,1].any fun i => yulTree l s (k+1) (2*p+i))

def yulAll (l : ℕ) : Bool :=
  (List.range 4).all fun i => !(yulTree l 26 2 (4+i))

set_option maxHeartbeats 48000000

theorem yul_search_37 : yulAll 37=true := by decide +kernel
theorem yul_search_13 : yulAll 13=true := by decide +kernel

#print axioms yul_search_37
#print axioms yul_search_13

end FiveSeedForest
