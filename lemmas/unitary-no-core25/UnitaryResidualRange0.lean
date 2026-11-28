import UnitaryResidualSmall
import UnitaryResidualPrimes
namespace UnitaryResidual
theorem reject0 {P : Finset ℕ} (C : Balance 0 P) : False := by
  apply kill (q:=2) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject1 {P : Finset ℕ} (C : Balance 1 P) : False := by
  have h3 : 3 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=2) C (by norm_num) ({3}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject2 {P : Finset ℕ} (C : Balance 2 P) : False := by
  have h13 : 13 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ P := child C (by norm_num) (by decide) (by decide) h13 (by decide +kernel)
  apply kill (q:=2) C (by norm_num) ({13,7}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject3 {P : Finset ℕ} (C : Balance 3 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject4 {P : Finset ℕ} (C : Balance 4 P) : False := by
  have h13 : 13 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ P := child C (by norm_num) (by decide) (by decide) h13 (by decide +kernel)
  have h17 : 17 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=2) C (by norm_num) ({13,7,17}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> assumption
theorem reject5 {P : Finset ℕ} (C : Balance 5 P) : False := by
  have h11 : 11 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({11}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject6 {P : Finset ℕ} (C : Balance 6 P) : False := by
  apply kill (q:=13) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject7 {P : Finset ℕ} (C : Balance 7 P) : False := by
  have h3 : 3 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h13 : 13 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ P := child C (by norm_num) (by decide) (by decide) h13 (by decide +kernel)
  have h43 : 43 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=2) C (by norm_num) ({3,13,7,43}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption
end UnitaryResidual
