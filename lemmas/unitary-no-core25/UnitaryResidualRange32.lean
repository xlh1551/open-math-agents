import UnitaryResidualSmall
import UnitaryResidualPrimes
namespace UnitaryResidual
theorem reject32 {P : Finset ℕ} (C : Balance 32 P) : False := by
  have h641 : 641 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h107 : 107 ∈ P := child C (by norm_num) (by decide) (by decide) h641 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({641,107}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject33 {P : Finset ℕ} (C : Balance 33 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject34 {P : Finset ℕ} (C : Balance 34 P) : False := by
  have h137 : 137 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h23 : 23 ∈ P := child C (by norm_num) (by decide) (by decide) h137 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({137,23}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject35 {P : Finset ℕ} (C : Balance 35 P) : False := by
  have h11 : 11 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({11}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject36 {P : Finset ℕ} (C : Balance 36 P) : False := by
  have h17 : 17 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({17}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject37 {P : Finset ℕ} (C : Balance 37 P) : False := by
  have h13 : 13 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h1777 : 1777 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=7) C (by norm_num) ({13,1777}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject38 {P : Finset ℕ} (C : Balance 38 P) : False := by
  have h457 : 457 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=229) C (by norm_num) ({457}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject39 {P : Finset ℕ} (C : Balance 39 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
end UnitaryResidual
