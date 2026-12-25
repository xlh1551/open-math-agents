import SaponariaDigit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def spnPhase (t e : ℕ) : Prop :=
  (t%4=0 ∧ e%4=1) ∨ (t%4=2 ∧ e%4=3) ∨ (t%4=3 ∧ e%4=1) ∨ (t%4=3 ∧ e%4=3)

theorem spn_shift (H : EndiveRecord e d j h u g m t f x q) (tp : 25≤t) :
    (pavY d m t+2*(2^(e%4)+1))%15=(8*2^(t-2)+jsnBottom q m t)%15 := by
  have off := H.offset
  have ou := H.ou
  have ux := H.ux
  have y0 := cms_low H (rfl : e%4=e%4)
  have sh := nerine_shift H.main (show j-x=m-t+1 by omega)
  have old := cms_shift H
  unfold endiveDiff at y0
  rw [Nat.add_mod (2^t) ((q-1)/2^u)] at y0
  rw [pow_one] at sh
  have four : 2^t=4*2^(t-2) := by
    calc
      2^t = 2^(2+(t-2)) := by rw [Nat.add_sub_of_le (by omega : 2≤t)]
      _ = 4*2^(t-2) := by rw [pow_add];norm_num
  unfold pavY jsnBottom
  omega

theorem spn_cases (tp : 25≤t) (odd : e%6=1) (dig : endiveDigit (r%15)=true)
    (md : (r+1+2*(2^(e%4)+1))%15=(11*2^(t-2)+b)%15)
    (bit : b=0 ∨ (b=1 ∧ r%15=0)) :
    b=0 ∧ spnPhase t e := by
  have tr := nerine_cycle (t-2)
  have eq : (r+1+2*(2^(e%4)+1))%15=(11*2^((t-2)%4)+b)%15 := by
    rw [md,Nat.add_mod (11*2^(t-2)),Nat.mul_mod 11,tr,←Nat.mul_mod,←Nat.add_mod]
  clear md tr
  have tt : (t-2)%4=0 ∨ (t-2)%4=1 ∨ (t-2)%4=2 ∨ (t-2)%4=3 := by omega
  have ew : e%4=1 ∨ e%4=3 := by omega
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at dig
  unfold spnPhase
  rcases tt with h|h|h|h <;> rcases ew with w|w <;> rw [h,w] at eq <;> omega

#print axioms spn_shift
#print axioms spn_cases

end FiveSeedForest
