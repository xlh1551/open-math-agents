import UnitaryResidualSmall
import UnitaryResidualPrimes
namespace UnitaryResidual
theorem reject24 {P : Finset ℕ} (C : Balance 24 P) : False := by
  have h13 : 13 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h97 : 97 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=7) C (by norm_num) ({13,97}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject25 {P : Finset ℕ} (C : Balance 25 P) : False := by
  have h11 : 11 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({11}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject26 {P : Finset ℕ} (C : Balance 26 P) : False := by
  have h53 : 53 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({53}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject27 {P : Finset ℕ} (C : Balance 27 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject28 {P : Finset ℕ} (C : Balance 28 P) : False := by
  have h17 : 17 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({17}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject29 {P : Finset ℕ} (C : Balance 29 P) : False := by
  have h59 : 59 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({59}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject30 {P : Finset ℕ} (C : Balance 30 P) : False := by
  apply kill (q:=13) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject31 {P : Finset ℕ} (C : Balance 31 P) : False := by
  have h715827883 : 715827883 ∈ P := root C prime715827883 (by decide) (by decide) (by decide +kernel)
  have h59 : 59 ∈ P := child C (by norm_num) (by decide) (by decide) h715827883 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({715827883,59}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
end UnitaryResidual
