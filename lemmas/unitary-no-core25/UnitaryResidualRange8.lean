import UnitaryResidualSmall
import UnitaryResidualPrimes
namespace UnitaryResidual
theorem reject8 {P : Finset ℕ} (C : Balance 8 P) : False := by
  have h13 : 13 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ P := child C (by norm_num) (by decide) (by decide) h13 (by decide +kernel)
  have h257 : 257 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 3 ∈ P := child C (by norm_num) (by decide) (by decide) h257 (by decide +kernel)
  have h43 : 43 ∈ P := child C (by norm_num) (by decide) (by decide) h257 (by decide +kernel)
  apply kill (q:=2) C (by norm_num) ({13,7,257,3,43}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
theorem reject9 {P : Finset ℕ} (C : Balance 9 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
theorem reject10 {P : Finset ℕ} (C : Balance 10 P) : False := by
  have h13 : 13 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h41 : 41 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=7) C (by norm_num) ({13,41}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject11 {P : Finset ℕ} (C : Balance 11 P) : False := by
  have h683 : 683 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({683}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject12 {P : Finset ℕ} (C : Balance 12 P) : False := by
  have h17 : 17 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({17}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl <;> assumption
theorem reject13 {P : Finset ℕ} (C : Balance 13 P) : False := by
  have h2731 : 2731 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h683 : 683 ∈ P := child C (by norm_num) (by decide) (by decide) h2731 (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({2731,683}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject14 {P : Finset ℕ} (C : Balance 14 P) : False := by
  have h29 : 29 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h113 : 113 ∈ P := root C (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply kill (q:=3) C (by norm_num) ({29,113}) ?_ (by decide +kernel)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption
theorem reject15 {P : Finset ℕ} (C : Balance 15 P) : False := by
  apply kill (q:=3) C (by norm_num) (∅) ?_ (by decide +kernel)
  exact Finset.empty_subset _
end UnitaryResidual
