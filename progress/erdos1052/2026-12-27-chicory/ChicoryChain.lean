import ChicoryMany

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

-- The 17 exception alone forces this chain, at any cost.
theorem chc_exception (D : Data n S) (bad : ¬8 ∣ n.factorization 17) :
    4 ∣ n.factorization 17 ∧ ¬8 ∣ n.factorization 17 ∧
      41761 ∈ crdOutside n S ∧ ¬13 ∣ n := by
  have sm : 17 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have first := crd_cover D sm
  have four : 4 ∣ n.factorization 17 :=
    cst_lift (cst_even D sm) (by decide : 5 ∣ 17^2+1)
      (cne_avoid D first (by decide) (by decide))
  have hit : 41761 ∣ crdPower n 17+1 := by
    by_contra no
    exact bad (cst_lift four (by decide : 41761 ∣ 17^4+1) no)
  have pr : Nat.Prime 41761 := by norm_num
  have pm := (cne_jump D first pr (by decide) hit).1
  refine ⟨four, bad, pm, ?_⟩
  intro th
  exact fork_blocked D pr (by decide) (by decide)
    (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp pm).1)
    (by norm_num : Nat.Prime 13) (by decide) (by decide) th (by decide)
    (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)

theorem chc_chain (D : Data n S) (bad : ¬8 ∣ n.factorization 17) :
    17 ∈ crdOutside n S ∧ 7 ∈ crdOutside n S ∧ 157 ∈ crdOutside n S ∧
    41761 ∈ crdOutside n S ∧ crdPower n 7 = 7 ∧ crdPower n 157 = 157 ∧
    crdPower n 41761 = 41761 ∧ 17^4 ≤ crdPower n 17 ∧
    (crdPower n 17 = 17^4 ∨ crdPower n 17 = 17^12 ∨ 2^50 ≤ crdPower n 17) := by
  obtain ⟨four, _, mid, _⟩ := chc_exception D bad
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

theorem chc_small11 (D : Data n S) (bad : ¬4 ∣ n.factorization 11)
    (small : crdPower n 11 < 2^50) :
    crdPower n 11 ∈ ([11^2,11^6,11^10,11^14] : List ℕ) := by
  have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have even := D.evenRepeated 11 sm (by decide)
  have lt : n.factorization 11 < 18 := by
    by_contra! high
    exact small.not_ge ((by decide : (2:ℕ)^50 ≤ 11^18).trans
      (Nat.pow_le_pow_right (by decide : 0 < 11) high))
  have cases : n.factorization 11 = 2 ∨ n.factorization 11 = 6 ∨
      n.factorization 11 = 10 ∨ n.factorization 11 = 14 := by omega
  rcases cases with h|h|h|h <;> rw [crdPower, h] <;> decide

theorem chc_small17 (D : Data n S) (bad : ¬8 ∣ n.factorization 17)
    (small : crdPower n 17 < 2^50) :
    crdPower n 17 ∈ ([17^4,17^12] : List ℕ) := by
  obtain ⟨_, _, _, _, _, _, _, _, cases⟩ := chc_chain D bad
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact cases.imp_right (fun h => h.resolve_right small.not_ge)

#print axioms chc_exception
#print axioms chc_chain
#print axioms chc_small11
#print axioms chc_small17

end FiveSeedForest
