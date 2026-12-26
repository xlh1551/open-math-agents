import WisteriopsisComplement

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wlw_node (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (low : jsnBottom q m t=2^(t-2)+r)
    (res : pavY d m t%15=(r+6)%15) (sum : pavC d (t-1)+(r+1)=2^(t-1))
    (dep : w+2≤t-1) (lo : 2≤r) (hi : r<2^w) (le : i≤t-2) :
    wlwNode w (r%15) (r%2^24%wlwGroup w) i ((d-1)%2^i) (pavY d m t%2^i) (r%2^i)=true := by
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  have node := vsc_node H tp low res le
  simp only [vscNode,Bool.and_eq_true,beq_iff_eq] at node
  obtain ⟨⟨⟨prod,small⟩,Aok⟩,Bok⟩ := node
  have pr := ((Nat.mod_modEq r (2^i)).mul_left ((d-1)%2^i+1)).symm
  have dg : vscDigit (r%15) (2^i) (pavY d m t%2^i)=true := by
    unfold vscDigit at *
    rw [show (r%15+6)%15=(r+6)%15 by omega]
    exact Bok
  simp only [wlwNode,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨prod.trans pr,small⟩,Aok⟩,dg⟩,?_⟩,?_⟩
  · split
    · exact wlw_high bad H tr mt sum (by omega)
    next ge =>
      have lt := hi.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_of_not_gt ge))
      rw [Nat.mod_eq_of_lt lt]
      simp [lo]
  by_cases eq : i=24
  · subst i
    simp
  simp [eq]

theorem wlw_path (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (low : jsnBottom q m t=2^(t-2)+r)
    (res : pavY d m t%15=(r+6)%15) (sum : pavC d (t-1)+(r+1)=2^(t-1))
    (dep : w+2≤t-1) (lo : 2≤r) (hi : r<2^w)
    (no : ¬wlwExcept w r) (fit : w ≤ i+s) (le : i+s≤t-2) :
    wlwWalk w (r%15) (r%2^24%wlwGroup w) s i ((d-1)%2^i) (pavY d m t%2^i) (r%2^i)=true := by
  induction s generalizing i with
  | zero =>
    rw [wlwWalk,Bool.and_eq_true]
    refine ⟨wlw_node bad H tp tr low res sum dep lo hi le,?_⟩
    have lt := hi.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show w ≤ i by omega))
    rw [Nat.mod_eq_of_lt lt]
    exact wlw_leaf bad no i
  | succ s ih =>
    rw [wlwWalk,Bool.and_eq_true]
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
    refine ⟨wlw_node bad H tp tr low res sum dep lo hi (by omega),
      List.any_eq_true.mpr ⟨z,hz,List.any_eq_true.mpr ⟨c,hc,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩⟩⟩
    have step := ih (i:=i+1) (by omega) (by omega)
    rwa [ec,eb,ez] at step

#print axioms wlw_node
#print axioms wlw_path

end FiveSeedForest
