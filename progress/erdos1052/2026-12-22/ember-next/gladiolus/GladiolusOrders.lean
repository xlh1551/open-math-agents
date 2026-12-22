import GladiolusSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glad_match (H : Sweetpea e d j h u g m q) (le : w≤j) :
    (d ≡ 1 [MOD 2^w]) ↔ (q ≡ 2^u+1 [MOD 2^w]) := by
  have main := H.lower.main.of_dvd (pow_dvd_pow 2 le)
  constructor
  · intro dm
    have hit := ((dm.symm.pow 2).mul_left (2^u)).add_right 1
    simpa only [one_pow,mul_one,one_mul] using ((hit.trans main).trans (dm.mul_right q)).symm
  intro qm
  let t := 2^u*d-1
  have pd := H.lower.big
  have big := Nat.le_mul_of_pos_left d (show 0<2^u by positivity)
  have tc : t+1=2^u*d := by unfold t;omega
  have ev := dvd_mul_of_dvd_left (dvd_pow_self 2 H.odd.pos.ne') d
  have ot := Nat.odd_iff.mpr (show t%2=1 by omega)
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr ot).pow_right w).symm
  apply Nat.ModEq.add_right_cancel' (d+1)
  rw [show t*d+(d+1)=(t+1)*d+1 by ring,tc,
    show 2^u*d*d+1=2^u*d^2+1 by ring,
    show t*1+(d+1)=t+1+d by ring,tc,show 2^u*d+d=d*(2^u+1) by ring]
  exact main.trans (qm.mul_left d)

theorem glad_orders (H : Sweetpea e d j h u g m q) (off : q≠2^u+1) :
    padicValNat 2 (d-1)=padicValNat 2 (elmDistance q (2^u+1)) := by
  have dp := H.lower.big
  have width : padicValNat 2 (d-1)<j := by
    by_contra! no
    have hit := (dog_order_iff dp j).mpr no
    exact dp.ne (hit.eq_of_lt_of_lt H.lower.below (by have := H.lower.below;omega)).symm
  unfold elmDistance
  rcases lt_or_gt_of_ne off with lt|gt
  · rw [Nat.sub_eq_zero_of_le lt.le,zero_add]
    apply dog_same dp lt width
    intro w le
    exact (glad_match H le).trans ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  rw [Nat.sub_eq_zero_of_le gt.le,add_zero]
  exact dog_same dp gt width (fun _ le => glad_match H le)

#print axioms glad_match
#print axioms glad_orders

end FiveSeedForest
