import ForsythiaUniform

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def gltPick (p l w t L n a : ℕ) : ℕ :=
  (2^((2*l+t-2)%12)+n/2^L+p-((a+1)^(p-2)*(2^(3*w-2)+1))%p)%p

def gltPairs (p l w t L n : ℕ) : List (ℕ × ℕ) :=
  ((List.range (p-1)).map fun a => (a,gltPick p l w t L n a)).filter fun v =>
    (List.range (L+1)).all fun j => ((2^j*v.2+n%2^L/2^(L-j)+1)%p != 0)

def gltTrim (p i a b : ℕ) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  S.filter fun v => ((v.1+2^i)%p != a%p) && ((v.2+2^i)%p != b%p)

def gltNode (N y i a b : ℕ) : Bool :=
  (((a+1)*b+1)%2^i == ((a+1)*N)%2^i) && (decide (3 < i) || a==0) &&
    lavDigit (2^i) a && vscDigit (y+9) (2^i) b

def gltY (t w N : ℕ) : ℕ := endiveDiff (2^t+N) (2^w+1)

def gltLift (N y : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | 0,i,a,b,S,T => gltNode N y i a b && !S.isEmpty && !T.isEmpty && arbPossible 11 i a
  | s+1,i,a,b,S,T => gltNode N y i a b && !S.isEmpty && !T.isEmpty &&
      [0,1].any fun c => [0,1].any fun d =>
        let A := a + c*2^i
        let B := b + d*2^i
        gltLift N y s (i+1) A B (gltTrim 7 (i+1) A B S) (gltTrim 13 (i+1) A B T)

def gltTest (l w t L n : ℕ) : Bool :=
  gltLift (n/2^L) (gltY t w (n/2^L)) 64 0 0 0 (gltPairs 7 l w t L n) (gltPairs 13 l w t L n)

theorem glt_populated {S : List (ℕ × ℕ)} {v : ℕ × ℕ} (hv : v ∈ S) :
    (!S.isEmpty) = true := by
  cases S <;> simp_all

#print axioms glt_populated

end FiveSeedForest
