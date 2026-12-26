import DaphneBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ercNode (w ρ C B i a b r : ℕ) : Bool :=
  let M := 2^i
  (((a+1)*b+2)%M == ((a+1)*r)%M) &&
    (decide (3 < i) || a == 0) && lavDigit M a && vscDigit (B+9) M b &&
    (if i<w then vscDigit (C+9) M (M-1-r) else decide (0<r) && r%15 == ρ)

def ercLeaf (w i a : ℕ) : Bool :=
  if w=31 then true
  else if w≤14 then arbPossible 11 i a && arbPossible 17 i a
  else arbPossible 7 i a && arbPossible 11 i a && arbPossible 13 i a && arbPossible 17 i a

def ercWalk (w ρ C B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,a,b,r => ercNode w ρ C B i a b r && ercLeaf w i a
  | s+1,i,a,b,r => ercNode w ρ C B i a b r &&
    (if i<w then [0,1] else [0]).any fun z => [0,1].any fun c => [0,1].any fun y =>
      ercWalk w ρ C B s (i+1) (a+2^i*c) (b+2^i*y) (r+2^i*z)

def ercTable (w s l : ℕ) : Bool :=
  ercWalk w 0 l 0 s 0 0 0 0 || ercWalk w l 0 l s 0 0 0 0

theorem erc_leaf (bad : PoppyBad e d) (w i : ℕ) : ercLeaf w i ((d-1)%2^i)=true := by
  unfold ercLeaf
  rw [arb_possible bad (by decide : Nat.Prime 7) (by decide) (by decide) i,
      arb_possible bad (by decide : Nat.Prime 11) (by decide) (by decide) i,
      arb_possible bad (by decide : Nat.Prime 13) (by decide) (by decide) i,
      arb_possible bad (by decide : Nat.Prime 17) (by decide) (by decide) i]
  simp

#print axioms erc_leaf

end FiveSeedForest
