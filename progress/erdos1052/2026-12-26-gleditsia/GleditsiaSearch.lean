import GleditsiaMask

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def gltWalk (l w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,k,p,n => cmsNode l w t k p n && gltTest l w t 22 n
  | r+1,k,p,n =>
    (cmsNode l w t k p n && !(znbHit l w t k p n)) && ((decide (t≤k) && znbEnd l w t k n) ||
      [0,1].any fun i => [0,1].any fun b => gltWalk l w t r (k+1) (2*p+i) (2*n+b))

def gltStart (l k p : ℕ) : Bool :=
  decide (30≤k) &&
  decide (2^((k+1)/2)*p<(2^((k+1)/2+1)-1)*2^k) &&
  gltReady k p && [1,3].any fun w => [0,1].any fun b =>
    gltTry k p w b && gltWalk l w (k+1) 22 k p (p^2/2^(k+2)+b)

def gltTree (l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,k,p => oleHigh l k p && gltStart l k p
  | s+1,k,p => oleHigh l k p && (gltStart l k p ||
      [0,1].any fun i => gltTree l s (k+1) (2*p+i))

def gltAll (l : ℕ) : Bool :=
  (List.range 4).all fun i => !(gltTree l 30 2 (4+i))

theorem glt_split (hk : k<30) (a : gltTree l s (k+1) (2*p)=false)
    (b : gltTree l s (k+1) (2*p+1)=false) : gltTree l (s+1) k p=false := by
  have stop : gltStart l k p=false := by simp [gltStart,Nat.not_le.mpr hk]
  rw [gltTree,stop]
  simp [a,b]

theorem glt_all (a : gltTree l 30 2 4=false) (b : gltTree l 30 2 5=false)
    (c : gltTree l 30 2 6=false) (d : gltTree l 30 2 7=false) : gltAll l=true := by
  have r : List.range 4 = [0,1,2,3] := by decide
  rw [gltAll,r]
  simp [a,b,c,d]

#print axioms glt_split
#print axioms glt_all

end FiveSeedForest
