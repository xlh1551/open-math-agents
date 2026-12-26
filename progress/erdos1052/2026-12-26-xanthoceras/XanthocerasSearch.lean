import WisteriopsisBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def xctList (N : ℕ) : Bool :=
  [4596736,9634816,9641401,12845056,16516096,19572080].contains N

def xctHit (t k n : ℕ) : Bool :=
  k == t+10 && n%2048 == 0 && xctList (n/2048)

def xctWalk (l w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,k,p,n => cmsNode l w t k p n && !(xctHit t k n)
  | r+1,k,p,n =>
    (cmsNode l w t k p n && !(xctHit t k n)) && ((decide (t≤k) && oleEnd l w t k n) ||
      [0,1].any fun i => [0,1].any fun b => xctWalk l w t r (k+1) (2*p+i) (2*n+b))

def xctStart (l k p : ℕ) : Bool :=
  decide (24≤k) && decide (p≠2^k) &&
  decide (2^((k+1)/2)*p<(2^((k+1)/2+1)-1)*2^k) &&
  [1,3].any fun w => [0,1].any fun b => xctWalk l w (k+1) 60 k p (p^2/2^(k+2)+b)

def xctTree (l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,k,p => oleHigh l k p && xctStart l k p
  | s+1,k,p => oleHigh l k p && (xctStart l k p ||
      [0,1].any fun i => xctTree l s (k+1) (2*p+i))

def xctAll (l : ℕ) : Bool :=
  (List.range 4).all fun i => !(xctTree l 23 2 (4+i))

set_option maxHeartbeats 48000000

theorem xct_search_1 : xctAll 1=true := by decide +kernel
theorem xct_search_13 : xctAll 13=true := by decide +kernel
theorem xct_search_17 : xctAll 17=true := by decide +kernel
theorem xct_search_29 : xctAll 29=true := by decide +kernel
theorem xct_search_37 : xctAll 37=true := by decide +kernel
theorem xct_search_41 : xctAll 41=true := by decide +kernel
theorem xct_search_49 : xctAll 49=true := by decide +kernel
theorem xct_search_53 : xctAll 53=true := by decide +kernel

#print axioms xct_search_1
#print axioms xct_search_13
#print axioms xct_search_17
#print axioms xct_search_29
#print axioms xct_search_37
#print axioms xct_search_41
#print axioms xct_search_49
#print axioms xct_search_53

end FiveSeedForest
