import SaponariaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem trd_top (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-2)=2^(t-2)) :
    jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)+1 ∧ 2*t-4≤m := by
  have off := H.offset
  have ou := H.ou
  have room := (nym_data bad H).2.1
  have lim := (dor_scale bad H (by omega) (by omega) head).1
  obtain ⟨r,eq,small⟩ := spn_above (D:=2^bayWidth d-d) (l:=bayWidth d-bayHeight d)
    head (by omega : t-2≤t-1) (by omega)
  change jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)+r at eq
  rw [show t-1-(t-2)=1 by omega,pow_one] at small
  have pos : r≠0 := by
    intro zero
    rw [zero,add_zero] at eq
    have late := spn_late bad H tp eq
    unfold spnLate at late
    omega
  exact ⟨by omega,by omega⟩

theorem trd_low (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-2)=2^(t-2)) :
    (q-1)/2^u=2^(t-3) ∧ ((d-1)/2^u)%15=3 := by
  have off := H.offset
  have ou := H.ou
  have mt : t≤m := by omega
  have suc : t-1+1=t := by omega
  have top := (trd_top bad H tp tr head).1
  have line := (spn_start bad H head tp (by omega) (by omega)).1
  have eq := pav_sum bad H (show t-1≤m by omega)
  rw [top,pow_succ'] at eq
  have two : 2^(t-1)=2*2^(t-2) := by rw [←pow_succ',show t-2+1=t-1 by omega]
  have four : 2^(t-2)=2*2^(t-3) := by rw [←pow_succ',show t-3+1=t-2 by omega]
  obtain ⟨b,bb,nb,_⟩ := pav_copy H suc.ge (suc.le.trans mt)
  rw [suc] at nb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
  have low : jsnBottom q m (t-1)=2^(t-3) := by omega
  rw [jsnBottom,show m-(t-1)=u by omega] at low
  refine ⟨low,?_⟩
  have yz := cms_low H er.symm
  rw [low] at yz
  unfold endiveDiff at yz
  rw [Nat.add_mod (2^t) (2^(t-3)),nerine_cycle t,nerine_cycle (t-3),tr,
      show (t-3)%4=3 by omega] at yz
  exact yz.symm

#print axioms trd_top
#print axioms trd_low

end FiveSeedForest
