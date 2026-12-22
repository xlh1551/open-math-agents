import WattleWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wattle_cover (r n : ℕ) :
    wattleWords r (n+12) ⊆
      (wattleWords ((4*(r+1))%7) (n+11)).image (wattlePut (n+12) 1 0) ∪
      (wattleWords ((2*(r+1))%7) (n+7)).image (wattlePut (n+12) 5 30) ∪
      (wattleWords ((r+1)%7) (n+3)).image (wattlePut (n+12) 9 510) ∪
      (wattleWords r n).image (wattlePut (n+12) 12 8190) := by
  intro z hz
  obtain ⟨p,H,rfl,rfl⟩ := (mem_filter.mp hz).2
  obtain ⟨v,x,link,phase,child⟩ := wattle_unfold H
  have xp := wattle_state child
  rcases (show v=1 ∨ v=5 ∨ v=9 ∨ 13≤v by omega) with rfl|rfl|rfl|big
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (wattle_put child (by omega) (by omega) (by omega))))
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (wattle_put child (by omega) (by omega) (by omega))))
  · exact mem_union_left _ (mem_union_right _
      (wattle_put child (by omega) (by omega) (by omega)))
  obtain ⟨y,Y,state,eq⟩ := wattle_strip H link phase child big
  exact mem_union_right _ (wattle_put Y state eq (by omega))

theorem wattle_card_step (r n : ℕ) :
    (wattleWords r (n+12)).card≤
      (wattleWords ((4*(r+1))%7) (n+11)).card+
      (wattleWords ((2*(r+1))%7) (n+7)).card+
      (wattleWords ((r+1)%7) (n+3)).card+
      (wattleWords r n).card := by
  apply (card_le_card (wattle_cover r n)).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ card_image_le
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ card_image_le
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

#print axioms wattle_cover
#print axioms wattle_card_step

end FiveSeedForest
