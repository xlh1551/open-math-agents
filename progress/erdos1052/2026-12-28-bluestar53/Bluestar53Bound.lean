import Bluestar53Mixed

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- In the small budget every cyclotomic index lies in the five dyadic
indices or is charged as a qualifying non-dyadic index. -/
theorem bst_cover (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : bstTest) (few : (antOther n S).card ≤ 4) :
    acnPairs n S ⊆ antDyads n S ∪ antOther n S := by
  rintro ⟨s,d⟩ zm
  obtain ⟨sm,dm⟩ := mem_sigma.mp zm
  change d ∈ acnIndices (n.factorization s) at dm
  have pos := (acn_base D sm).2
  have odd := Nat.not_dvd_divMaxPow (by decide : 1 < 2) pos.ne'
  have row := axp_row (padicValNat 2 (n.factorization s)) odd
  rw [Nat.pow_padicValNat_mul_divMaxPow] at row
  rw [←row] at dm
  obtain ⟨a,am,rfl⟩ := mem_image.mp dm
  by_cases one : a = 1
  · rw [one,mul_one]
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨s,sm,rfl⟩))
  exact mem_union.mpr (Or.inr (bst_divisor D large cost at60 test sm few
    (Nat.dvd_of_mem_divisors am) one))

#print axioms bst_cover

theorem bst_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : bstTest) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 9 := by
  rw [←ant_card D]
  by_contra! many
  have few := bst_count D large cost at60 many
  have five := (ant_five D large cost at60).1
  have bound := (card_le_card (bst_cover D large cost at60 test few)).trans (card_union_le _ _)
  omega

#print axioms bst_bound

end FiveSeedForest
