import ZelkovaRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] quillAll

theorem zelk_cover (step : YlangStep D a) (room : a ≤ A) (E : ℕ)
    (limit : ∀ M : ℕ, 0 < M → M < 2^(w+2*A+2) → M.divisors.card ≤ T) :
    (zelkSlice E D A (2^w)).card ≤ 1+(zelkCodes A w).card*T := by
  have sub : zelkSlice E D A (2^w) ⊆ {0} ∪ (zelkCodes A w).biUnion (zelkGroup E D A w) := by
    intro i hi
    by_cases zero : i = 0
    · exact mem_union_left _ (mem_singleton.mpr zero)
    obtain ⟨lt,bad⟩ := mem_filter.mp hi
    exact mem_union_right _ (mem_biUnion.mpr (zelk_assign step bad
      (Nat.pos_of_ne_zero zero) (mem_range.mp lt)))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_singleton]
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _c ∈ zelkCodes A w, T := by
      apply sum_le_sum
      intro c _
      obtain ⟨M,pos,sz,le⟩ := zelk_group step room E w c
      exact le.trans (limit M pos sz)
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem zelk_codes (A w : ℕ) :
    33^(w+A+4)*(zelkCodes A w).card ≤
      (4*776057)*((w+1)*(A+1))*40^(w+A+4) := by
  unfold zelkCodes
  simp only [card_product,card_range]
  calc
    _ = (4*((w+1)*(A+1)))*(33^(w+A+4)*(quillAll (w+A+4)).card) := by ring
    _ ≤ (4*((w+1)*(A+1)))*(776057*40^(w+A+4)) :=
      Nat.mul_le_mul_left _ (quill_all_count _)
    _ = _ := by ring

#print axioms zelk_cover
#print axioms zelk_codes

end FiveSeedForest
