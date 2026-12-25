import SaponariaPersist

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def spnLate (t e : ℕ) : Prop :=
  t%4=3 ∧ e%4=3 ∨ t%4=0 ∧ e%4=1

theorem spn_late (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)) :
    spnLate t e := by
  have off := H.offset
  have ou := H.ou
  have mt : t≤m := by omega
  have suc : t-1+1=t := by omega
  have line := (spn_start bad H head tp (by omega) le_rfl).1
  have eq := pav_sum bad H (show t-1≤m by omega)
  rw [head,pow_succ'] at eq
  have two : 2^(t-1)=2*2^(t-2) := by rw [←pow_succ',show t-2+1=t-1 by omega]
  have four : 2^(t-2)=2*2^(t-3) := by rw [←pow_succ',show t-3+1=t-2 by omega]
  obtain ⟨b,bb,nb,yb⟩ := pav_copy H suc.ge (suc.le.trans mt)
  rw [suc] at nb yb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
  have low : jsnBottom q m (t-1)=2^(t-3) := by omega
  have yp : endiveDigit (pavY d m (t-1)%15)=true := endive_digit H.band.legal _
  have yc : endiveDigit (pavY d m t%15)=true := endive_digit H.band.legal _
  have yz := (pav_double yp yc (by omega)).1
  rw [jsnBottom,show m-(t-1)=u by omega] at low
  rw [pavY,show m-(t-1)=u by omega] at yz
  exact mlv_cases bad H (by omega) low yz

#print axioms spn_late

end FiveSeedForest
