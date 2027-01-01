import Bluestar53Part2Base17From09

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem bstPart2Base19From13Slice0 : bstSlice 19 2 13 16 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base19From13Slice0

theorem bstPart2Base19From13Slice1 : bstSlice 19 2 16 20 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base19From13Slice1

theorem bstPart2Base19From13Slice2 : bstSlice 19 2 20 24 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base19From13Slice2

theorem bstPart2Base19From13Slice3 : bstSlice 19 2 24 28 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base19From13Slice3

theorem bstPart2Base19From13 : bstPart 19 2 13 28 := by
  intro t tm k km
  obtain ⟨tl,th⟩ := mem_Ico.mp tm
  obtain ⟨kl,kh⟩ := mem_Ico.mp (mem_filter.mp km).1
  by_cases hit0 : t < 16
  · exact bstPart2Base19From13Slice0 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit1 : t < 20
  · exact bstPart2Base19From13Slice1 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit2 : t < 24
  · exact bstPart2Base19From13Slice2 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  exact bstPart2Base19From13Slice3 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)

#print axioms bstPart2Base19From13

end FiveSeedForest
