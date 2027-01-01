import Bluestar53Part2Base19From13

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem bstPart2Base53From18Slice0 : bstSlice 53 2 18 22 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base53From18Slice0

theorem bstPart2Base53From18Slice1 : bstSlice 53 2 22 26 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base53From18Slice1

theorem bstPart2Base53From18Slice2 : bstSlice 53 2 26 28 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base53From18Slice2

theorem bstPart2Base53From18 : bstPart 53 2 18 28 := by
  intro t tm k km
  obtain ⟨tl,th⟩ := mem_Ico.mp tm
  obtain ⟨kl,kh⟩ := mem_Ico.mp (mem_filter.mp km).1
  by_cases hit0 : t < 22
  · exact bstPart2Base53From18Slice0 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit1 : t < 26
  · exact bstPart2Base53From18Slice1 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  exact bstPart2Base53From18Slice2 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)

#print axioms bstPart2Base53From18

end FiveSeedForest
