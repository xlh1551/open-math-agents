import FiveNoFiveExactBinary
namespace FiveNoFive

/-- A residue-two factor of the binary seed rules out the mixed index. -/
theorem index13909 : BadIndex 13909 :=
  badIndex_divisor (v:=59641793) (by decide) (power_div (fuel:=14) (by decide) (by decide) (by decide +kernel))

theorem exclusive_binary_indices {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    ¬ (7∣padicValNat 2 n ∧ 1987∣padicValNat 2 n) := by
  rintro ⟨a,b⟩
  exact index13909 D ((by decide : Nat.Coprime 7 1987).mul_dvd_of_dvd_of_dvd a b)

theorem residual_small_product {n : ℕ} {S : Finset ℕ} (D : Data n S) (idx : 1987∣padicValNat 2 n) :
    ∏ q ∈ (2^(padicValNat 2 n)+1).primeFactors.filter (· ≤ 100000), q = 35769 := by
  have no7 : ¬7∣padicValNat 2 n := fun d => exclusive_binary_indices D ⟨d,idx⟩
  simpa only [if_pos idx,if_neg no7] using binary_small_product D

theorem possible_small_products {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    let part := ∏ q ∈ (2^(padicValNat 2 n)+1).primeFactors.filter (· ≤ 100000), q
    part = 3 ∨ part = 129 ∨ part = 35769 := by
  dsimp only
  by_cases idx : 1987∣padicValNat 2 n
  · exact Or.inr (Or.inr (residual_small_product D idx))
  · have product := binary_small_product D
    dsimp only at product
    rw [if_neg idx] at product
    by_cases seven : 7∣padicValNat 2 n
    · exact Or.inr (Or.inl (by simpa only [if_pos seven] using product))
    · exact Or.inl (by simpa only [if_neg seven] using product)
end FiveNoFive
#print axioms FiveNoFive.possible_small_products
