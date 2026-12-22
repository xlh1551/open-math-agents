import YellowwoodPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yellow_dyadic (pos : 0<D) (dy : D<2^y) (bnd : b≤2*w) (E : ℕ) :
    (ylangIndices E D b w).card^162≤2^(9500+155*w+45*y) := by
  let T := ylangIndices E D b w
  let P := fun i : ℕ => Nat.log 2 (E+D*i)≤yellowCut w y
  let U := T.filter P
  let V := T.filter (fun i => ¬P i)
  have sum : U.card+V.card=T.card := card_filter_add_card_filter_not (s:=T) P
  have bad : ∀i∈T,YlangBad (E+D*i) (2*w) := by
    intro i hi
    obtain ⟨ep,d,fail,hit⟩ := (mem_filter.mp hi).2
    exact ⟨ep,d,fail,by omega⟩
  have early := yellow_small U pos (fun i h => bad i (mem_filter.mp h).1)
    (t:=yellowCut w y) (fun _ h => (mem_filter.mp h).2)
  have count := yellow_count V (ylang_step pos) dy (fun i h => bad i (mem_filter.mp h).1)
    (fun _ h => mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1)
    (fun _ h => Nat.lt_of_not_ge (mem_filter.mp h).2)
  have late := (Nat.mul_le_mul_left _ count).trans (yellow_codes w)
  have out := yellow_sum (yellow_early_power early) (yellow_late_power y late)
  rw [sum] at out
  exact out

#print axioms yellow_dyadic

end FiveSeedForest
