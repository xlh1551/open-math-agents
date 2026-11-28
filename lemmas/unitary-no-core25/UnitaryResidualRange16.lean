import UnitaryResidualSmall
import UnitaryResidualPrimes
namespace UnitaryResidual
theorem reject16 {P : Finset ℕ} (C : Balance 16 P) : False := by
  have h65537 : 65537 ∈ P := root C prime65537 (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({65537}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject17 {P : Finset ℕ} (C : Balance 17 P) : False := by
  have h43691 : 43691 ∈ P := root C prime43691 (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({43691}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject18 {P : Finset ℕ} (C : Balance 18 P) : False := by
  apply kill (q:=13) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject19 {P : Finset ℕ} (C : Balance 19 P) : False := by
  have h174763 : 174763 ∈ P := root C prime174763 (by decide) (by decide) (by decide +kernel)
  have h43691 : 43691 ∈ P := child C prime43691 (by decide) (by decide) h174763 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({174763,43691}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject20 {P : Finset ℕ} (C : Balance 20 P) : False := by
  have h17 : 17 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({17}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject21 {P : Finset ℕ} (C : Balance 21 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject22 {P : Finset ℕ} (C : Balance 22 P) : False := by
  have h397 : 397 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h199 : 199 ∈ P := child C (by norm_num) (by decide) (by decide) h397 (by decide +kernel)
  apply kill (q:=5) C (by norm_num) ({397,199}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject23 {P : Finset ℕ} (C : Balance 23 P) : False := by
  have h2796203 : 2796203 ∈ P := root C prime2796203 (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({2796203}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
end UnitaryResidual
