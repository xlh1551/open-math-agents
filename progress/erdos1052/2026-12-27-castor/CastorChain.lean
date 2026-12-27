import CastorMany

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem csr_chain (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3) :
    17 ∈ crdOutside n S ∧ 7 ∈ crdOutside n S ∧ 157 ∈ crdOutside n S ∧
    41761 ∈ crdOutside n S ∧ crdPower n 7 = 7 ∧ crdPower n 157 = 157 ∧
    crdPower n 41761 = 41761 ∧ 17^4 ≤ crdPower n 17 ∧
    (crdPower n 17 = 17^4 ∨ crdPower n 17 = 17^12 ∨ 2^50 ≤ crdPower n 17) := by
  obtain ⟨four, bad, mid, _⟩ := cst_exception D large cost
  have sm : 17 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have first := crd_cover D sm
  have x := (crl_plain D mid (outside_actual D (by decide))).1
  have seven := ctn_force D (by norm_num : Nat.Prime 7) (by decide) mid (by rw [x]; decide)
  have x7 := (crl_plain D seven (outside_actual D (by decide))).1
  obtain ⟨last, y⟩ := cne_jump D mid (by norm_num : Nat.Prime 157) (by decide)
    (by rw [x]; decide)
  have pm := (mem_sdiff.mp first).1
  have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
    D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  refine ⟨first, seven, last, mid, x7, y, x,
    Nat.pow_le_pow_right (by decide : 0 < 17) (Nat.le_of_dvd pos four), ?_⟩
  have split : n.factorization 17 = 4 ∨ n.factorization 17 = 12 ∨
      20 ≤ n.factorization 17 := by omega
  rcases split with eq|eq|big
  · exact Or.inl (by rw [crdPower, eq])
  · exact Or.inr (Or.inl (by rw [crdPower, eq]))
  exact Or.inr (Or.inr ((by decide : (2:ℕ)^50 ≤ 17^20).trans
    (Nat.pow_le_pow_right (by decide : 0 < 17) big)))

-- A seven-term prefix costs at least thirteen powers of two. Six large
-- terms still outside this prefix then force the last price in the list.
theorem csr_price {M m t : ℕ} (ht : t = 41 ∨ t = 53)
    (pair : (M,m) ∈ crlTable t) (tall : 19 ≤ m) :
    M = 330773 ∧ m = 19 := by
  have lookup : ∀ P ∈ crlTable t, 19 ≤ P.2 → P.1 = 330773 ∧ P.2 = 19 := by
    rcases ht with rfl|rfl <;> decide
  exact lookup _ pair tall

theorem csr_drop {x y : ℕ} (hx : 17^4 ≤ x) (hy : 121 ≤ y) :
    5*(330773*((x+1)*((y+1)*(32*(62*(8*(158*41762))))))) ≤
    4*(2^19*(x*(y*(31*(61*(7*(157*41761))))))) := by
  linarith only [hx, hy, Nat.mul_le_mul_left x hy, Nat.mul_le_mul_right y hx]

#print axioms csr_chain
#print axioms csr_price
#print axioms csr_drop

end FiveSeedForest
