import SaponariaThird

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spn_persist (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (head : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (tp : 25≤t) (floor : t/2≤a) (cap : a≤t-1)
    (low : t≤k) (deep : k≤m) (narrow : k≤2*a+2) :
    jsnBottom q m k+pavC d (k-1)+1=3*2^(k-2) := by
  by_cases edge : k=2*a+2 ∧ k<m
  · rcases spn_pair bad H head (by omega : 2≤k) (by omega) narrow deep with line|one
    · exact line
    exact (spn_outer bad H head tp floor edge.1 edge.2 (by omega)).elim
  exact spn_line bad H head tp floor cap low deep (by omega)

theorem spn_run (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (head : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (tp : 25≤t) (floor : t/2≤a) (cap : a≤t-1)
    (low : t≤k) (deep : k+r≤m) (narrow : k+r≤2*a+2) :
    pavY d m (k+r)+pavC d (k+r-1)+1=2^r*(pavY d m k+pavC d (k-1)+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih (by omega) (by omega)
    have line := spn_persist bad H head tp floor cap (by omega : t≤k+r) (by omega) (by omega)
    have next := spn_persist bad H head tp floor cap (by omega : t≤k+r+1) (by omega) (by omega)
    rw [show k+r+1-1=k+r by omega] at next
    have step := spn_complement H tp (by omega) (by omega) line next
    rw [←Nat.add_assoc,show k+r+1-1=k+r by omega,step,prev,pow_succ',mul_assoc]

theorem spn_block (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (head : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (tp : 25≤t) (floor : t/2≤a) (cap : a≤t-1)
    (low : t≤k) (deep : k+4≤m) (narrow : k+4≤2*a+2)
    (cz : pavC d (k-1)%15=0) (yz : pavY d m k%15=0) :
    (pavC d (k+4-1)=16*pavC d (k-1) ∧ pavY d m (k+4)=16*pavY d m k+15) ∨
    (pavC d (k+4-1)=16*pavC d (k-1)+15 ∧ pavY d m (k+4)=16*pavY d m k) := by
  have run := spn_run bad H head tp floor cap low deep narrow
  have line := spn_persist bad H head tp floor cap (by omega) deep narrow
  have z := spn_zero bad H tp (by omega) deep line
  obtain ⟨lo,hi⟩ := qis_block bad H (show k-1+4≤m by omega)
  rw [show k-1+4=k+4-1 by omega] at lo hi
  rw [show (2:ℕ)^4=16 by decide] at lo hi run
  have zc : pavC d (k+4-1)%15=0 := by clear line;omega
  clear line z
  by_cases eq : pavC d (k+4-1)=16*pavC d (k-1)
  · exact Or.inl ⟨eq,by omega⟩
  have more : pavC d (k+4-1)=16*pavC d (k-1)+15 := by
    clear run
    omega
  exact Or.inr ⟨more,by omega⟩

#print axioms spn_persist
#print axioms spn_run
#print axioms spn_block

end FiveSeedForest
