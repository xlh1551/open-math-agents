import UnitaryResidualSmall
import UnitaryResidualPrimes
namespace UnitaryResidual
theorem reject48 {P : Finset ℕ} (C : Balance 48 P) : False := by
  have h13 : 13 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h193 : 193 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h97 : 97 ∈ P := child C (by norm_num) (by decide) (by decide) h193 (by decide +kernel)
  apply kill (q:=7) C (by norm_num) ({13,193,97}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> assumption
theorem reject49 {P : Finset ℕ} (C : Balance 49 P) : False := by
  have h43 : 43 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h11 : 11 ∈ P := child C (by norm_num) (by decide) (by decide) h43 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({43,11}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject50 {P : Finset ℕ} (C : Balance 50 P) : False := by
  apply kill (q:=5) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject51 {P : Finset ℕ} (C : Balance 51 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject52 {P : Finset ℕ} (C : Balance 52 P) : False := by
  have h17 : 17 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({17}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject53 {P : Finset ℕ} (C : Balance 53 P) : False := by
  have h107 : 107 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({107}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject54 {P : Finset ℕ} (C : Balance 54 P) : False := by
  apply kill (q:=13) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject55 {P : Finset ℕ} (C : Balance 55 P) : False := by
  apply kill (q:=11) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
end UnitaryResidual
