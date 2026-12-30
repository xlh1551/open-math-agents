import Wormwood53Budget

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

theorem wmw_room (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    vltReady n S (anchorForest n S \ wmwKeys) wmwPool.toFinset := by
  let H := anchorForest n S
  have shape := (scl_equality D large cost).1
  have vector : chvVector (sourceForest n S 2) 53 = tmxH50.1 :=
    ((trx_complete D large cost).2 at60).2.1
  have keys := wmw_inside D large cost at60
  have sub : H ⊆ sourceForest n S 2 := erase_subset _ _
  have cap := wmw_cap sub keys vector
  have room := vlt_start D shape (chr_anchor n S) cap (Subset.refl H)
    (val_sub cap (Subset.refl H))
  refine ⟨sdiff_subset.trans (chr_anchor n S).1, disjoint_left.mpr ?_, ?_⟩
  · intro q qm hit
    exact (mem_sdiff.mp qm).2 (wmw_keys.2.1 hit)
  intro r rm p pr ne dv
  obtain ⟨wherep, rest⟩ := room r rm p pr ne dv
  refine ⟨wherep.imp_right ?_, rest⟩
  intro old
  rcases mem_union.mp old with used | spare
  · exact wmw_unused D shape ((chr_anchor n S).1.trans (erase_subset _ _))
      keys rm (mem_inter.mp used).2 pr ne dv
  exact wmw_keys.2.2.1 spare

#print axioms wmw_room

end FiveSeedForest
