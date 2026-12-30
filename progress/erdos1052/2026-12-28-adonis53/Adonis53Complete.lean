import Adonis53Split

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- Twenty-one ordinary outside roots would reserve twenty-one slots
at 2^24. Every remaining selection fails the verified terminal test. -/
theorem ado_roots (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ((crdOutside n S \ S).filter (yrrRoot n S)).card ≤ 20 := by
  by_contra! many
  have num : (adoRoots n S).card = 21 :=
    le_antisymm (acr_roots D large cost at60) many
  have far : 20 < ((kdnOutside n S false \ trfBase).filter fun q => 2^24 ≤ q).card := by
    apply many.trans_le
    apply card_le_card
    intro q qm
    obtain ⟨m, big⟩ := ado_root_mem D large cost at60 qm
    have miss : q ∉ trfBase := fun h =>
      (trf_size.2 q h).not_ge ((by decide : 2887 ≤ 2^24).trans big.le)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp m).1, miss⟩, big.le⟩
  exact ado_reject_tail D large cost at60 num
    (zzp_reached D large cost at60 (by decide : 58000 ≤ 2^24) far ado_test)

theorem ado_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 20 :=
  (acn_divisors D large (scl_equality D large cost).1).trans (ado_roots D large cost at60)

theorem ado_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 20 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 => many.not_ge (ado_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms ado_roots
#print axioms ado_complete
#print axioms ado_raise

end FiveSeedForest
