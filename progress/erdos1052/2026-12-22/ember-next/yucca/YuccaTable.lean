import YuccaBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yucca_table (lo : 3≤u) (hi : u≤37) (ou : u%2=1) :
    yuccaCheck u (yuccaWidth u)=true := by
  by_cases small : u≤31
  · have hit := yucca_first ⟨(u-3)/2,by omega⟩
    dsimp only at hit
    rwa [show 2*((u-3)/2)+3=u by omega] at hit
  rcases (show u=33 ∨ u=35 ∨ u=37 by omega) with rfl|rfl|rfl
  · exact yucca_middle.1
  · exact yucca_middle.2
  exact yucca_high

theorem yucca_rule (H : YuccaInput u w d q) (ou : u%2=1) (le : w≤yuccaWidth u) :
    39≤u := by
  have low := H.wl
  have high := H.wu
  by_contra! small
  have vu : yuccaWidth u≤u := by unfold yuccaWidth;omega
  exact yucca_sound (yucca_weaken H le vu) (yucca_table (by omega) (by omega) ou)

theorem yucca_long (H : YuccaInput u ((u+3)/2) d q) (ou : u%2=1) : 53≤u := by
  have lo := yucca_rule H ou (le_max_left _ _)
  by_contra! small
  exact yucca_sound H (yucca_band lo (by omega) ou)

#print axioms yucca_table
#print axioms yucca_rule
#print axioms yucca_long

end FiveSeedForest
