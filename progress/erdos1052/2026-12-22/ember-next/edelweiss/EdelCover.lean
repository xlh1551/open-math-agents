import EdelWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem edel_cover (r n : ℕ) :
    edelWords r (n+4) ⊆
      (edelWords (edelF r) (n+3)).image (wattlePut (n+4) 1 0) ∪
      (edelWords (edelG r) n).image (wattlePut (n+4) 4 30) := by
  intro z hz
  obtain ⟨p,H,rfl,rfl⟩ := (mem_filter.mp hz).2
  obtain ⟨v,x,link,phase,unit,child⟩ := edel_unfold H
  rcases (show v=1 ∨ 5≤v by omega) with rfl|big
  · have state : (x+1)%1001=edelF ((p+1)%1001) := by
      unfold edelF
      rw [link,pow_one]
      have u := (Nat.mod_modEq (2*x) 1001).mul_left 501
      rw [←mul_assoc] at u
      have eq := (show 501*2 ≡ 1 [MOD 1001] by decide).mul_right x
      rw [one_mul] at eq
      exact ((u.trans eq).add_right 1).symm
    exact mem_union_left _ (edel_put child state (by have := unit.1;omega) (by omega))
  obtain ⟨y,Y,state,eq⟩ := edel_strip link phase unit child big
  exact mem_union_right _ (edel_put Y state eq (by omega))

theorem edel_card_step (r n : ℕ) :
    (edelWords r (n+4)).card≤
      (edelWords (edelF r) (n+3)).card+(edelWords (edelG r) n).card := by
  apply (card_le_card (edel_cover r n)).trans
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

#print axioms edel_cover
#print axioms edel_card_step

end FiveSeedForest
