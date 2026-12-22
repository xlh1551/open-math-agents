import SalviaDifference

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem salvia_digits (odd : Odd D) (unit : Odd b)
    (states : ∀ k<4096, ∃ W : ℕ, D*W+(A+k*(2^v*b)) ≡ 0 [MOD 2^(v+12)] ∧
      W/2^v%4096≠2634) : False := by
  have ex : ∀ k : ℕ, ∃ W : ℕ, k<4096 → D*W+(A+k*(2^v*b)) ≡ 0 [MOD 2^(v+12)] ∧
      W/2^v%4096≠2634 := by
    intro k
    by_cases lt : k<4096
    · obtain ⟨W,hw⟩ := states k lt
      exact ⟨W,fun _ => hw⟩
    exact ⟨0,fun h => (lt h).elim⟩
  choose t ht using ex
  let g := fun k => t k/2^v%4096
  have sub : (range 4096).image g ⊆ range 4096 := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  have inj : Set.InjOn g (range 4096 : Finset ℕ) := by
    intro i hi j hj eq
    have it := mem_range.mp hi
    have jt := mem_range.mp hj
    exact (salvia_distinct odd unit (ht i it).1 (ht j jt).1 eq).eq_of_lt_of_lt it jt
  have full := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj])
  have hit : 2634∈(range 4096).image g := by rw [full];exact mem_range.mpr (by decide)
  obtain ⟨i,hi,eq⟩ := mem_image.mp hit
  exact (ht i (mem_range.mp hi)).2 eq

#print axioms salvia_digits

end FiveSeedForest
