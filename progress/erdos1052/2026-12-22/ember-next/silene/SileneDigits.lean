import SileneDistinct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem silene_digits (legal : Ivy (d-1)) (odd : Odd D) (unit : Odd b)
    (states : ∀ k<8, ∃ i : ℕ, D*((d-1)/2^i)+(A+k*(2^v*b)) ≡ 0 [MOD 2^(v+3)]) : False := by
  have ex : ∀ k : ℕ, ∃ i : ℕ, k<8 → D*((d-1)/2^i)+(A+k*(2^v*b)) ≡ 0 [MOD 2^(v+3)] := by
    intro k
    by_cases lt : k<8
    · obtain ⟨i,hi⟩ := states k lt
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h => (lt h).elim⟩
  choose t ht using ex
  let g := fun k => (d-1)/2^(t k)/2^v%8
  have sub : (range 8).image g ⊆ range 8 := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  have inj : Set.InjOn g (range 8 : Finset ℕ) := by
    intro i hi j hj eq
    have it := mem_range.mp hi
    have jt := mem_range.mp hj
    exact (silene_distinct odd unit (ht i it) (ht j jt) eq).eq_of_lt_of_lt it jt
  have full := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj])
  have hit : 2∈(range 8).image g := by rw [full];decide
  obtain ⟨i,hi,eq⟩ := mem_image.mp hit
  exact iris_forbidden legal (t i+v) (by rw [pow_add,←Nat.div_div_eq_div_mul];exact eq)

#print axioms silene_digits

end FiveSeedForest
