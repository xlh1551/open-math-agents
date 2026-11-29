import FourthFamilyResult
import FourthWallWitness
namespace UnitaryFourthFree
/-- Wall's number is the unique possibility in the residue-two class with repeated odd part 5^4. -/
theorem wall_characterization (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) ∧
      n.factorization 5=4 ∧ padicValNat 2 n % 4=2) ↔ n=146361946186458562560000 := by
  constructor
  · rintro ⟨h,hs,he,h4⟩
    by_cases hm : 128 ≤ padicValNat 2 n
    · exact (Global.excludes_fourth h hs he hm h4).elim
    · exact Small.only_wall_below_128 h hs he (by omega) h4
  · rintro rfl
    obtain ⟨a,b,c⟩ := Small.wall_factors
    exact ⟨Small.wall_unitary,a,b,by rw [c]⟩
#print axioms wall_characterization
end UnitaryFourthFree
