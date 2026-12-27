import HalesiaStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def hlsLength (t : ℕ) : ℕ := if t ≤ 35 then 49 else 22

def hlsWalk (l w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,k,p,n => hlsNode l w t k p n && gltTest l w t (hlsLength t) n
  | r+1,k,p,n =>
    (hlsNode l w t k p n && !(znbHit l w t k p n)) && ((decide (t≤k) && znbEnd l w t k n) ||
      (hlsTop k p).any fun i => (hlsLow w t k n).any fun b => hlsWalk l w t r (k+1) (2*p+i) (2*n+b))

def hlsStart (l k p : ℕ) : Bool :=
  decide (33≤k) &&
  decide (2^((k+1)/2)*p<(2^((k+1)/2+1)-1)*2^k) &&
  gltReady k p && [1,3].any fun w => [0,1].any fun b =>
    gltTry k p w b && hlsWalk l w (k+1) (hlsLength (k+1)) k p (p^2/2^(k+2)+b)

theorem hls_early (hk : k<33) : hlsStart l k p=false := by
  simp [hlsStart,Nat.not_le.mpr hk]

#print axioms hls_early

end FiveSeedForest
