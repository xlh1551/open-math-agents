import UnitaryResidualSmall
import UnitaryResidualPrimes
namespace UnitaryResidual
theorem reject40 {P : Finset ℕ} (C : Balance 40 P) : False := by
  have h257 : 257 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h43 : 43 ∈ P := child C (by norm_num) (by decide) (by decide) h257 (by decide +kernel)
  have h11 : 11 ∈ P := child C (by norm_num) (by decide) (by decide) h43 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({257,43,11}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> assumption
theorem reject41 {P : Finset ℕ} (C : Balance 41 P) : False := by
  have h83 : 83 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({83}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject42 {P : Finset ℕ} (C : Balance 42 P) : False := by
  apply kill (q:=13) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject43 {P : Finset ℕ} (C : Balance 43 P) : False := by
  have h2932031007403 : 2932031007403 ∈ P := root C prime2932031007403 (by decide) (by decide) (by decide +kernel)
  have h83 : 83 ∈ P := child C (by norm_num) (by decide) (by decide) h2932031007403 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({2932031007403,83}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject44 {P : Finset ℕ} (C : Balance 44 P) : False := by
  have h17 : 17 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({17}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject45 {P : Finset ℕ} (C : Balance 45 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject46 {P : Finset ℕ} (C : Balance 46 P) : False := by
  have h13 : 13 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h277 : 277 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h139 : 139 ∈ P := child C (by norm_num) (by decide) (by decide) h277 (by decide +kernel)
  apply kill (q:=7) C (by norm_num) ({13,277,139}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> assumption
theorem reject47 {P : Finset ℕ} (C : Balance 47 P) : False := by
  have h283 : 283 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h71 : 71 ∈ P := child C (by norm_num) (by decide) (by decide) h283 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({283,71}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
end UnitaryResidual
