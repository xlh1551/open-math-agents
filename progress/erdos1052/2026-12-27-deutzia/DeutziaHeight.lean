import CynaraTests

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s : ℕ} {S : Finset ℕ} {b : Bool}

-- Adapt the level-eight obstruction for 79 from FiveNoFiveNewLevels.
theorem deu_prime : Nat.Prime 2021377 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=21)
    (fs:=[(2,11),(3,1),(7,1),(47,1)]) (by decide) (by decide) ?_
    (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> norm_num1

-- Level eight for 17,19,41,53 uses divisors from FiveNoFiveExtraLevels
-- and FiveNoFiveLevels1. Their residue alone gives the contradiction.
theorem deu_lift (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (sm : s ∈ S.erase 11) : 512 ∣ n.factorization s := by
  have high := (clv_complete D large).2.2 s sm
  obtain ⟨ne, mem⟩ := mem_erase.mp sm
  have first := crd_cover D mem
  rcases ctr_cases D mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact cst_lift high (by decide : 416420137483480695801857 ∣ 17^256+1)
      (cne_avoid D first (by decide) (by decide))
  · exact cst_lift high (by decide : 295667201 ∣ 19^256+1)
      (cne_avoid D first (by decide) (by decide))
  · exact cst_lift high (by decide : 59393 ∣ 41^256+1)
      (cne_avoid D first (by decide) (by decide))
  · exact cst_lift high (by decide : 36353 ∣ 53^256+1)
      (cne_avoid D first (by decide) (by decide))
  apply cst_lift high (by decide : 2021377 ∣ 79^256+1)
  intro hit
  obtain ⟨mid, x⟩ := cne_jump D first deu_prime (by decide) hit
  exact cne_avoid D mid (v:=23) (by decide) (by decide) (by rw [x]; decide)

theorem deu_height (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sm : s ∈ cynH S b) :
    2^2048 ≤ crdPower n s := by
  have mem := cyn_sub S b sm
  by_cases eq : s = 11
  · subst s
    have four : 4 ∣ n.factorization 11 := by
      by_contra miss
      rw [cynH, if_pos (hb.mpr miss)] at sm
      exact notMem_erase _ _ sm
    exact (by decide : 2^2048 ≤ 11^2048).trans (cin_height D mem (cne_extra D four))
  have low : 17 ≤ s := by
    rcases ctr_cases D mem with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  exact (by decide : 2^2048 ≤ 17^512).trans ((Nat.pow_le_pow_left low 512).trans
    (cin_height D mem (deu_lift D large (mem_erase.mpr ⟨eq, mem⟩))))

#print axioms deu_prime
#print axioms deu_lift
#print axioms deu_height

end FiveSeedForest
