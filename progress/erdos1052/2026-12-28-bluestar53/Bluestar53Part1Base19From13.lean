import Bluestar53Part1Base17From12

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem bstPart1Base19From13Slice0 : bstSlice 19 1 13 14 3 101 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base19From13Slice0

theorem bstPart1Base19From13Slice1 : bstSlice 19 1 13 14 101 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base19From13Slice1

theorem bstPart1Base19From13Slice2 : bstSlice 19 1 14 15 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base19From13Slice2

theorem bstPart1Base19From13Slice3 : bstSlice 19 1 15 17 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base19From13Slice3

theorem bstPart1Base19From13Slice4 : bstSlice 19 1 17 21 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base19From13Slice4

theorem bstPart1Base19From13Slice5 : bstSlice 19 1 21 25 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base19From13Slice5

theorem bstPart1Base19From13Slice6 : bstSlice 19 1 25 28 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base19From13Slice6

theorem bstPart1Base19From13 : bstPart 19 1 13 28 := by
  intro t tm k km
  obtain ⟨tl,th⟩ := mem_Ico.mp tm
  obtain ⟨kl,kh⟩ := mem_Ico.mp (mem_filter.mp km).1
  by_cases hit0 : t < 14 ∧ k < 101
  · exact bstPart1Base19From13Slice0 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit1 : t < 14
  · exact bstPart1Base19From13Slice1 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit2 : t < 15
  · exact bstPart1Base19From13Slice2 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit3 : t < 17
  · exact bstPart1Base19From13Slice3 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit4 : t < 21
  · exact bstPart1Base19From13Slice4 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit5 : t < 25
  · exact bstPart1Base19From13Slice5 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  exact bstPart1Base19From13Slice6 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)

#print axioms bstPart1Base19From13

end FiveSeedForest
