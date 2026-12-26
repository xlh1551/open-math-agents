import ViscariaSuffix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def vscWalk (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,A,B => vscNode r i A B
  | s+1,i,A,B => vscNode r i A B && [0,1].any fun b => [0,1].any fun c =>
      vscWalk r s (i+1) (A+2^i*b) (B+2^i*c)

theorem vsc_reach (H : EndiveRecord e d j h u g m t f x q)
    (tp : 25≤t) (low : jsnBottom q m t=2^(t-2)+r) (res : pavY d m t%15=(r+6)%15)
    (le : i+s≤t-2) : vscWalk r s i ((d-1)%2^i) (pavY d m t%2^i)=true := by
  induction s generalizing i with
  | zero =>
    rw [vscWalk]
    exact vsc_node H tp low res le
  | succ s ih =>
    rw [vscWalk,Bool.and_eq_true]
    obtain ⟨b,hb,eb⟩ := lav_child (d-1) i
    obtain ⟨c,hc,ec⟩ := lav_child (pavY d m t) i
    refine ⟨vsc_node H tp low res (by omega),List.any_eq_true.mpr
      ⟨b,hb,List.any_eq_true.mpr ⟨c,hc,?_⟩⟩⟩
    have step := ih (i:=i+1) (by omega)
    rwa [eb,ec] at step

def vscTree (s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,c,r => endiveDigit (c%15) && decide (2≤r) && vscWalk r s 0 0 0
  | w+1,c,r => endiveDigit (c%15) &&
      [0,1].any fun b => vscTree s w (2*c+1-b) (2*r+b)

set_option maxHeartbeats 12000000

theorem vsc_table : vscTree 22 17 0 0=false := by decide +kernel

#print axioms vsc_reach
#print axioms vsc_table

end FiveSeedForest
