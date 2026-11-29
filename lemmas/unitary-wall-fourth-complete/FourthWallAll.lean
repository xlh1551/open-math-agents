import FourthNecessaryResidue
import FourthWallCharacterization
namespace UnitaryFourthFree
/-- Wall's number is the only unitary perfect number with 5 as its sole repeated odd prime to exponent four. -/
theorem wall_only (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) ∧
      n.factorization 5=4) ↔ n=146361946186458562560000 := by
  constructor
  · rintro ⟨h,hs,he⟩
    exact (wall_characterization n).mp ⟨h,hs,he,necessary_residue h hs he⟩
  · intro eq
    obtain ⟨a,b,c,_⟩ := (wall_characterization n).mpr eq
    exact ⟨a,b,c⟩
#print axioms wall_only
end UnitaryFourthFree
