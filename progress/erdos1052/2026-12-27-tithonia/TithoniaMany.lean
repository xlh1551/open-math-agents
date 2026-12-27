import TithoniaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def tthAll :=
  (range 255).biUnion fun i => tthTail (3+2*i) ∪ tthTail (4+2*i)

theorem tth_pair_card (i : ℕ) :
    (tthTail (3+2*i) ∪ tthTail (4+2*i)).card≤(95+50*i)*tthQ := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (tth_tail_card _) (tth_tail_card _)).trans
  rw [tthWidth,if_neg (by omega),tthWidth,if_pos (by omega)]
  exact le_of_eq (by ring)

theorem tth_sum (N : ℕ) : ∑ i ∈ range N, (95+50*i) = N*(70+25*N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih];ring

theorem tth_all_card : tthAll.card≤1643475*tthQ := by
  unfold tthAll
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range 255) (fun i _ => tth_pair_card i)).trans
  rw [←sum_mul,tth_sum]

theorem tth_all_mem (ml : 3≤m) (mh : m≤512) (hit : e∈tthTail m) : e∈tthAll := by
  unfold tthAll
  rw [mem_biUnion]
  by_cases odd : m%2=1
  · refine ⟨(m-3)/2,mem_range.mpr (by omega),?_⟩
    apply mem_union_left
    rwa [show 3+2*((m-3)/2)=m by omega]
  refine ⟨(m-4)/2,mem_range.mpr (by omega),?_⟩
  apply mem_union_right
  rwa [show 4+2*((m-4)/2)=m by omega]

#print axioms tth_pair_card
#print axioms tth_sum
#print axioms tth_all_card
#print axioms tth_all_mem

end FiveSeedForest
