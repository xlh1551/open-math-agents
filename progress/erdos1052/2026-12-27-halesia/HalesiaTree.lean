import HalesiaPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def hlsC (k p : ℕ) := endiveDiff (2^(k+1)) (p+1)

def hlsWait (c : ℕ) : ℕ :=
  if c=0 then 0 else if c=1 then 3 else if c=3 then 2 else 1

def hlsTick (r : ℕ) : ℕ := if r=0 then 3 else r-1

def hlsRun (l : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,k,p,_ => hlsStart l k p
  | s+1,k,p,r => hlsStart l k p ||
    hlsRun l s (k+1) (2*p) (hlsTick r) ||
    (r == 0 && hlsHigh l (k+1) (2*p+1) && hlsRun l s (k+1) (2*p+1) 0)

def hlsTree (l s k p : ℕ) : Bool :=
  endiveDigit (hlsC k p) && (if 2<k ∧ p%2=0 then true else hlsHigh l k p) &&
    hlsRun l s k p (hlsWait (hlsC k p))

def hlsAll (l : ℕ) : Bool :=
  (List.range 4).all fun i => !(hlsTree l 35 2 (4+i))

theorem hls_zero (ok : endiveDigit (hlsC k p)=true) :
    endiveDigit (hlsC (k+1) (2*p))=true ∧
    hlsWait (hlsC (k+1) (2*p))=hlsTick (hlsWait (hlsC k p)) := by
  have eq : hlsC (k+1) (2*p)=(2*hlsC k p+1)%15 := by
    unfold hlsC endiveDiff
    rw [pow_succ' 2 (k+1)]
    omega
  rw [eq]
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq,or_assoc] at ok
  rcases ok with h|h|h|h <;> rw [h] <;> decide

theorem hls_one (zero : hlsWait (hlsC k p)=0) : hlsC (k+1) (2*p+1)=0 := by
  have c : hlsC k p=0 := by unfold hlsWait at zero;split_ifs at zero;omega
  unfold hlsC endiveDiff at c ⊢
  rw [pow_succ' 2 (k+1)]
  omega

theorem hls_split (start : 2≤k) (hk : k<33)
    (a : hlsTree l s (k+1) (2*p)=false) (b : hlsTree l s (k+1) (2*p+1)=false) :
    hlsTree l (s+1) k p=false := by
  by_contra! no
  have hit : hlsTree l (s+1) k p=true := by simpa using no
  rw [hlsTree,Bool.and_eq_true,Bool.and_eq_true,hlsRun,hls_early hk,Bool.false_or,
    Bool.or_eq_true] at hit
  obtain ⟨⟨dig,_⟩,left|right⟩ := hit
  · obtain ⟨ok,eq⟩ := hls_zero dig
    rw [hlsTree,ok,if_pos (by omega : 2<k+1 ∧ 2*p%2=0),eq,left] at a
    contradiction
  rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at right
  obtain ⟨⟨zero,test⟩,child⟩ := right
  rw [hlsTree,hls_one zero,if_neg (by omega : ¬(2<k+1 ∧ (2*p+1)%2=0)),test,
    show hlsWait 0=0 by rfl,child] at b
  contradiction

theorem hls_all (a : hlsTree l 35 2 4=false) (b : hlsTree l 35 2 5=false)
    (c : hlsTree l 35 2 6=false) (d : hlsTree l 35 2 7=false) : hlsAll l=true := by
  have r : List.range 4 = [0,1,2,3] := by decide
  rw [hlsAll,r]
  simp [a,b,c,d]

#print axioms hls_zero
#print axioms hls_one
#print axioms hls_split
#print axioms hls_all

end FiveSeedForest
