import FourthWallAll
import UnitaryCore25Nonexistence
import QuinaryExponentSurvey

namespace UnitaryQuinarySieve

/-- With 5 as the only repeated odd prime, Wall's number is the only example
whose exponent of 5 is at most 555. There is no limit on its binary exponent. -/
theorem wall_through_555 (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧
      (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧
      n.factorization 5≤555) ↔ n=146361946186458562560000 := by
  constructor
  · rintro ⟨h,hs,small⟩
    rcases below_556 h hs small with two|four
    · exact (UnitaryGeneral.core25_impossible n h hs two).elim
    · exact (UnitaryFourthFree.wall_only n).mp ⟨h,hs,four⟩
  · intro eq
    obtain ⟨h,hs,four⟩ := (UnitaryFourthFree.wall_only n).mpr eq
    exact ⟨h,hs,by omega⟩

theorem new_example_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ne : n≠146361946186458562560000) : 556≤n.factorization 5 := by
  by_contra! small
  exact ne ((wall_through_555 n).mp ⟨h,hs,by omega⟩)

#print axioms wall_through_555
#print axioms new_example_exponent
end UnitaryQuinarySieve
