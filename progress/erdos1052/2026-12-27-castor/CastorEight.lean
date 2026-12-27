import CastorEleven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p : ℕ} {S : Finset ℕ}

theorem csr_height (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3) :
    ∀ p ∈ S.erase 17, 256 ∣ n.factorization p ∧ 2^1024 ≤ crdPower n p := by
  intro p h
  obtain ⟨ne, sm⟩ := mem_erase.mp h
  by_cases eq : p = 11
  · subst p
    have dv := cne_bridge D (csr_eleven D large cost)
    have pm := (mem_sdiff.mp (crd_cover D sm)).1
    have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
      D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    refine ⟨(by decide : 256 ∣ 512).trans dv, ?_⟩
    rw [show (1024:ℕ)=2*512 by decide, pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 2^2 ≤ 11) 512).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_dvd pos dv))
  exact csr_high D (mem_erase.mpr ⟨ne, mem_erase.mpr ⟨eq, sm⟩⟩)

theorem csr_plain (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (mem : p ∈ crdOutside n S) (ne : p ≠ 17) (small : crdPower n p < 2^50) :
    p ∉ S ∧ crdPower n p = p ∧ p.Prime ∧ p%6 = 1 := by
  have out : p ∉ S := fun h => small.not_ge
    ((by decide : (2:ℕ)^50 ≤ 2^1024).trans
      (csr_height D large cost p (mem_erase.mpr ⟨ne, h⟩)).2)
  exact ⟨out, crl_plain D mem out⟩

theorem csr_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3) :
    2048 ∣ n.factorization 11 ∧
      8 ≤ ((crdOutside n S \ {17}).filter fun p => 2^50 ≤ crdPower n p).card := by
  refine ⟨cne_extra D (csr_eleven D large cost), ?_⟩
  have facts : (S.erase 17).card = 4 ∧ S \ S.erase 17 = {17} := by
    rcases D.shape with e|e <;> rw [e] <;> decide
  have count := csr_many D cost (erase_subset 17 S) (csr_height D large cost)
  rw [facts.1, facts.2] at count
  exact count

#print axioms csr_height
#print axioms csr_plain
#print axioms csr_complete

end FiveSeedForest
