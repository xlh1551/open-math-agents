import EricaStart
import EricaTables

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem erc_node (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t) (low : jsnBottom q m t=2^(t-2)+r)
    (sum : pavC d (t-1)+(r+1)=2^(t-1))
    (dep : w+2≤t-1) (lo : 0<r) (hi : r<2^w) (le : i≤t-2) :
    ercNode w (r%15) (pavC d (t-1)%15) (pavY d m t%15)
      i ((d-1)%2^i) (pavY d m t%2^i) (r%2^i)=true := by
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  have legal := H.band.legal
  have dv := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases large : 3 < i
    · exact Or.inl large
    have eight := H.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  have prod := vsc_mod H (by omega) low le
  have pr := ((Nat.mod_modEq r (2^i)).mul_left ((d-1)%2^i+1)).symm
  simp only [ercNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨⟨prod.trans pr,base⟩,dv⟩,erc_low H i⟩,?_⟩
  split
  · exact erc_high bad H mt sum (by omega)
  next ge =>
    have lt := hi.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_of_not_gt ge))
    rw [Nat.mod_eq_of_lt lt]
    simp [lo]

theorem erc_path (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t) (low : jsnBottom q m t=2^(t-2)+r)
    (sum : pavC d (t-1)+(r+1)=2^(t-1))
    (dep : w+2≤t-1) (lo : 0<r) (hi : r<2^w)
    (le : i+s≤t-2) :
    ercWalk w (r%15) (pavC d (t-1)%15) (pavY d m t%15) s
      i ((d-1)%2^i) (pavY d m t%2^i) (r%2^i)=true := by
  induction s generalizing i with
  | zero =>
    rw [ercWalk,Bool.and_eq_true]
    exact ⟨erc_node bad H tp low sum dep lo hi le,erc_leaf bad _ _⟩
  | succ s ih =>
    rw [ercWalk,Bool.and_eq_true]
    obtain ⟨c,hc,ec⟩ := lav_child (d-1) i
    obtain ⟨b,hb,eb⟩ := lav_child (pavY d m t) i
    have ch : ∃ z ∈ (if i<w then [0,1] else [0]), r%2^(i+1)=r%2^i+2^i*z := by
      split
      · exact lav_child r i
      next ge =>
        have lt := hi.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_of_not_gt ge))
        have lt' := lt.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_succ i))
        exact ⟨0,by simp,by simp [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt']⟩
    obtain ⟨z,hz,ez⟩ := ch
    refine ⟨erc_node bad H tp low sum dep lo hi (by omega),
      List.any_eq_true.mpr ⟨z,hz,List.any_eq_true.mpr ⟨c,hc,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩⟩⟩
    have step := ih (i:=i+1) (by omega)
    rwa [ec,eb,ez] at step

#print axioms erc_node
#print axioms erc_path

end FiveSeedForest
