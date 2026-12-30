import Acer53Split

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

theorem acr_test : zzpRoot acrFinish (21+1) (2^24) = true := by
  decide +kernel

/-- Twenty-two roots would all be large. The search then forces a
remaining size and prefix price incompatible with the exact balance. -/
theorem acr_roots (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ((crdOutside n S \ S).filter (yrrRoot n S)).card ≤ 21 := by
  by_contra! many
  have far : 21 < ((kdnOutside n S false \ trfBase).filter fun q => 2^24 ≤ q).card := by
    apply many.trans_le
    apply card_le_card
    intro q qm
    obtain ⟨m, hit⟩ := mem_filter.mp qm
    have big := ywx_complete D large cost at60 m hit
    have inside : q ∈ kdnOutside n S false := by simpa [kdnOutside, clvDrop] using m
    have miss : q ∉ trfBase := fun h =>
      (trf_size.2 q h).not_ge ((by decide : 2887 ≤ 2^24).trans big.le)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨inside, miss⟩, big.le⟩
  exact acr_reject D large cost at60 many
    (zzp_reached D large cost at60 (by decide : 58000 ≤ 2^24) far acr_test)

theorem acr_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 21 :=
  (acn_divisors D large (scl_equality D large cost).1).trans (acr_roots D large cost at60)

theorem acr_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 21 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 => many.not_ge (acr_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms acr_test
#print axioms acr_roots
#print axioms acr_complete
#print axioms acr_raise

end FiveSeedForest
