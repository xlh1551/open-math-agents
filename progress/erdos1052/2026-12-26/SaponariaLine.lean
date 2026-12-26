import SaponariaStart

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spn_step (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (low : t≤k) (deep : k+1≤m)
    (line : jsnBottom q m k+pavC d (k-1)+1=3*2^(k-2))
    (one : jsnBottom q m (k+1)+pavC d k=3*2^(k+1-2)) :
    pavC d k%15=1 ∨ pavY d m (k+1)%15=1 := by
  obtain ⟨b,bb,nb,yb⟩ := pav_copy H (by omega) deep
  have suc : k-1+1=k := by omega
  obtain ⟨i,ii,ci⟩ := pav_child bad H (show k-1+1≤m by omega)
  rw [suc] at ci
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb ii
  rw [show k+1-2=k-2+1 by omega,pow_succ] at one
  have z := spn_zero bad H tp low (by omega) line
  omega

theorem spn_line (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (head : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (tp : 25≤t) (floor : t/2≤a) (cap : a≤t-1)
    (low : t≤k) (deep : k≤m) (narrow : k<2*a+2 ∨ (k=2*a+2 ∧ k=m)) :
    jsnBottom q m k+pavC d (k-1)+1=3*2^(k-2) := by
  induction k,low using Nat.le_induction with
  | base => exact (spn_start bad H head tp floor cap).1
  | succ k low ih =>
    have prev := ih (by omega) (by omega)
    rcases spn_pair bad H head (by omega : 2≤k+1) (by omega) (by omega) deep with h|h
    · exact h
    obtain ⟨cz,yz⟩ := spn_double bad H head tp (by omega) (by omega) deep (by omega) (by omega)
    rw [show k+1-1=k by omega] at h cz
    have turn := spn_step bad H tp low deep prev (by omega)
    omega

theorem spn_complement (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (low : t≤k) (deep : k+1≤m)
    (line : jsnBottom q m k+pavC d (k-1)+1=3*2^(k-2))
    (next : jsnBottom q m (k+1)+pavC d k+1=3*2^(k+1-2)) :
    pavY d m (k+1)+pavC d k+1=2*(pavY d m k+pavC d (k-1)+1) := by
  obtain ⟨b,_,nb,yb⟩ := pav_copy H (by omega) deep
  rw [show k+1-2=k-2+1 by omega,pow_succ] at next
  omega

#print axioms spn_step
#print axioms spn_line
#print axioms spn_complement

end FiveSeedForest
