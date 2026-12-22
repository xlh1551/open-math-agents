import QuillWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem quill_cover (r n : ℕ) :
    quillWords r (n+4) ⊆
      (quillWords (quillF r) (n+3)).image (wattlePut (n+4) 1 0) ∪
      (quillWords (quillG r) n).image (wattlePut (n+4) 4 30) := by
  intro z hz
  obtain ⟨p,H,rfl,rfl⟩ := (mem_filter.mp hz).2
  obtain ⟨v,x,link,phase,unit,child⟩ := quill_unfold H
  rcases (show v=1 ∨ 5≤v by omega) with rfl|big
  · have state : (x+1)%17017=quillF ((p+1)%17017) := by
      unfold quillF
      rw [link,pow_one]
      have u := (Nat.mod_modEq (2*x) 17017).mul_left 8509
      rw [←mul_assoc] at u
      have eq := (show 8509*2 ≡ 1 [MOD 17017] by decide).mul_right x
      rw [one_mul] at eq
      exact ((u.trans eq).add_right 1).symm
    exact mem_union_left _ (quill_put child state (by have := unit.1;omega) (by omega))
  obtain ⟨y,Y,state,eq⟩ := quill_strip link phase unit child big
  exact mem_union_right _ (quill_put Y state eq (by omega))

theorem quill_card_step (r n : ℕ) :
    (quillWords r (n+4)).card≤
      (quillWords (quillF r) (n+3)).card+(quillWords (quillG r) n).card := by
  apply (card_le_card (quill_cover r n)).trans
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

#print axioms quill_cover
#print axioms quill_card_step

end FiveSeedForest
