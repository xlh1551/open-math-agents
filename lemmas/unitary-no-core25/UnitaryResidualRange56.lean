import UnitaryResidualSmall
import UnitaryResidualPrimes
namespace UnitaryResidual
theorem reject56 {P : Finset ℕ} (C : Balance 56 P) : False := by
  have h257 : 257 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h43 : 43 ∈ P := child C (by norm_num) (by decide) (by decide) h257 (by decide +kernel)
  have h11 : 11 ∈ P := child C (by norm_num) (by decide) (by decide) h43 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({257,43,11}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> assumption
theorem reject57 {P : Finset ℕ} (C : Balance 57 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject58 {P : Finset ℕ} (C : Balance 58 P) : False := by
  have h107367629 : 107367629 ∈ P := root C prime107367629 (by decide) (by decide) (by decide +kernel)
  have h421 : 421 ∈ P := child C (by norm_num) (by decide) (by decide) h107367629 (by decide +kernel)
  have h211 : 211 ∈ P := child C (by norm_num) (by decide) (by decide) h421 (by decide +kernel)
  have h53 : 53 ∈ P := child C (by norm_num) (by decide) (by decide) h211 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({107367629,421,211,53}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption
theorem reject59 {P : Finset ℕ} (C : Balance 59 P) : False := by
  have h2833 : 2833 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=13) C (by norm_num) ({2833}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject60 {P : Finset ℕ} (C : Balance 60 P) : False := by
  have h17 : 17 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({17}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject61 {P : Finset ℕ} (C : Balance 61 P) : False := by
  have h768614336404564651 : 768614336404564651 ∈ P := root C prime768614336404564651 (by decide) (by decide) (by decide +kernel)
  have h2833 : 2833 ∈ P := child C (by norm_num) (by decide) (by decide) h768614336404564651 (by decide +kernel)
  apply kill (q:=13) C (by norm_num) ({768614336404564651,2833}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject62 {P : Finset ℕ} (C : Balance 62 P) : False := by
  have h5581 : 5581 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2791 : 2791 ∈ P := child C (by norm_num) (by decide) (by decide) h5581 (by decide +kernel)
  have h349 : 349 ∈ P := child C (by norm_num) (by decide) (by decide) h2791 (by decide +kernel)
  apply kill (q:=5) C (by norm_num) ({5581,2791,349}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> assumption
theorem reject63 {P : Finset ℕ} (C : Balance 63 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
end UnitaryResidual
