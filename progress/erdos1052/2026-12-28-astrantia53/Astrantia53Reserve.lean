import Astrantia53Spare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- A reserve of 22 at this threshold leaves only a congruence
obstruction. No ordered step or partition is required. -/
theorem asr_test :
    anxEarly 22 (2^27) 0 0 (fun _ => true) (fun _ _ => true)
      (fun _ _ _ _ => true) = true := by
  decide +kernel

#print axioms asr_test

theorem asr_cover : anxCover 22 (2^27) 0 0 := by
  intro u x h path
  exact ⟨fun _ => true,fun _ _ => true,fun _ _ _ _ => true,
    asr_test,rfl,rfl,fun _ _ => rfl⟩

#print axioms asr_cover

theorem asr_large (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ((kdnOutside n S false).filter fun q => 2^27 ≤ q).card ≤ 21 :=
  anx_bound (k := 21) D large cost at60 (by decide : 58000 ≤ 2^27) asr_cover

#print axioms asr_large

/-- All roots are above 2^27, even when they are below 2^107. -/
theorem asr_room (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (angHigh n S ∪ adoRoots n S).card ≤ 21 := by
  apply le_trans _ (asr_large D large cost at60)
  apply card_le_card
  intro q qm
  rcases mem_union.mp qm with high|root
  · obtain ⟨m,big⟩ := mem_filter.mp high
    exact mem_filter.mpr ⟨m,(by decide : (2:ℕ)^27 ≤ 2^107).trans big⟩
  obtain ⟨out,hit⟩ := mem_filter.mp root
  exact mem_filter.mpr ⟨(mem_sdiff.mp (ado_root_mem D large cost at60 root).1).1,
    (aml_complete D large cost at60 out hit).le⟩

#print axioms asr_room

end FiveSeedForest
