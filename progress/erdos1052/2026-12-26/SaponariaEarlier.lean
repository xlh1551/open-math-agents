import SaponariaResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spn_earlier (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (tr : t%4=3) (er : e%4=1) :
    jsnTop d (bayWidth d) (bayHeight d) (t-3)≠2^(t-3) := by
  intro head
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  have room := (nym_data bad H).2.1
  have line := (spn_start bad H head tp (by omega) (by omega)).1
  obtain ⟨cz,yz⟩ := spn_both bad H tp tr er line
  obtain ⟨r,eq,small⟩ := spn_above (D:=2^bayWidth d-d) (l:=bayWidth d-bayHeight d)
    head (by omega : t-3≤t-1) (by omega)
  change jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)+r at eq
  rw [show t-1-(t-3)=2 by omega,show (2:ℕ)^2=4 by decide] at small
  have sum := pav_sum bad H (show t-1≤m by omega)
  rw [pow_succ' 2 (t-1)] at sum
  have two : 2^(t-1)=2*2^(t-2) := by rw [←pow_succ',show t-2+1=t-1 by omega]
  have cm := nerine_cycle (t-2)
  rw [show (t-2)%4=1 by omega,pow_one] at cm
  have four : 4∣2^(t-2) := pow_dvd_pow 2 (by omega : 2≤t-2)
  have three : jsnBottom q m t%4=3 := by omega
  have hit := spn_modfour H three
  omega

#print axioms spn_earlier

end FiveSeedForest
