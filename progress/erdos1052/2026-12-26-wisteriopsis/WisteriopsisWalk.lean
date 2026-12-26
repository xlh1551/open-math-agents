import WisteriopsisSeven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def wlwGroup (w : ℕ) : ℕ := if w=29 then 1 else 17

def wlwNode (w ρ j i A B r : ℕ) : Bool :=
  let M := 2^i
  (((A+1)*B+2)%M == ((A+1)*r)%M) &&
    (decide (3 < i) || A == 0) && lavDigit M A && vscDigit ρ M B &&
    (if i<w then vscDigit (25-ρ) M (M-1-r) else decide (2≤r) && r%15 == ρ) &&
    (!(i == 24) || r%wlwGroup w == j)

def wlwExcept (w r : ℕ) : Prop :=
  w=29 ∧ r ∈ [281155584,281156641,504367104,504368161]

def wlwLeaf (w i A r : ℕ) : Bool :=
  if w=29 then !(decide (r ∈ [281155584,281156641,504367104,504368161]))
  else wlwPossible i A

def wlwWalk (w ρ j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,A,B,r => wlwNode w ρ j i A B r && wlwLeaf w i A r
  | s+1,i,A,B,r => wlwNode w ρ j i A B r &&
    (if i<w then [0,1] else [0]).any fun b => [0,1].any fun c => [0,1].any fun d =>
      wlwWalk w ρ j s (i+1) (A+2^i*c) (B+2^i*d) (r+2^i*b)

def wlwTable (w s : ℕ) : Bool :=
  [1,9].any fun ρ => (List.range (wlwGroup w)).any fun j => wlwWalk w ρ j s 0 0 0 0

theorem wlw_leaf (bad : PoppyBad e d) (no : ¬wlwExcept w r) (i : ℕ) :
    wlwLeaf w i ((d-1)%2^i) r=true := by
  unfold wlwLeaf
  split
  next hh =>
    have h : r ∉ [281155584,281156641,504367104,504368161] := fun hr => no ⟨hh,hr⟩
    simp [h]
  exact wlw_seven bad i

#print axioms wlw_leaf

end FiveSeedForest
