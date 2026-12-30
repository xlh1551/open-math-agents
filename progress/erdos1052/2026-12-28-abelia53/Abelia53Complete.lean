import Ziziphus53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Reserving twenty-three slots at 2^24 rules out every prefix, without
any additional height hypothesis or test at the end of the list. -/
theorem abl_test : zzpRoot (fun _ _ _ _ => false) (22+1) (2^24) = true := by
  decide +kernel

variable {n : ℕ} {S : Finset ℕ}

theorem abl_large (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ((crdOutside n S \ S).filter fun q => 2^24 ≤ q).card ≤ 22 := by
  by_contra! many
  have far : 22 < ((kdnOutside n S false \ trfBase).filter fun q => 2^24 ≤ q).card := by
    apply many.trans_le
    apply card_le_card
    intro q qm
    obtain ⟨m, big⟩ := mem_filter.mp qm
    have inside : q ∈ kdnOutside n S false := by simpa [kdnOutside, clvDrop] using m
    have miss : q ∉ trfBase := fun h =>
      (trf_size.2 q h).not_ge ((by decide : 2887 ≤ 2^24).trans big)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨inside, miss⟩, big⟩
  obtain ⟨_, _, _, _, _, _, _, pass⟩ :=
    zzp_reached D large cost at60 (by decide : 58000 ≤ 2^24) far abl_test
  exact Bool.false_ne_true pass

/-- Yew places every ordinary outside root above the same threshold. -/
theorem abl_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ((crdOutside n S \ S).filter (yrrRoot n S)).card ≤ 22 := by
  refine le_trans (card_le_card ?_) (abl_large D large cost at60)
  intro q qm
  obtain ⟨m, hit⟩ := mem_filter.mp qm
  exact mem_filter.mpr ⟨m, (ywx_complete D large cost at60 m hit).le⟩

#print axioms abl_test
#print axioms abl_large
#print axioms abl_complete

end FiveSeedForest
