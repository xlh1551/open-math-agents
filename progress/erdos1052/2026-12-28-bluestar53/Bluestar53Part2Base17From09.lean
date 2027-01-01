import Bluestar53Part2Base11From12

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem bstPart2Base17From09Slice0 : bstSlice 17 2 9 10 3 73 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice0

theorem bstPart2Base17From09Slice1 : bstSlice 17 2 9 10 73 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice1

theorem bstPart2Base17From09Slice2 : bstSlice 17 2 10 11 3 103 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice2

theorem bstPart2Base17From09Slice3 : bstSlice 17 2 10 11 103 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice3

theorem bstPart2Base17From09Slice4 : bstSlice 17 2 11 12 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice4

theorem bstPart2Base17From09Slice5 : bstSlice 17 2 12 13 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice5

theorem bstPart2Base17From09Slice6 : bstSlice 17 2 13 14 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice6

theorem bstPart2Base17From09Slice7 : bstSlice 17 2 14 17 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice7

theorem bstPart2Base17From09Slice8 : bstSlice 17 2 17 21 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice8

theorem bstPart2Base17From09Slice9 : bstSlice 17 2 21 25 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice9

theorem bstPart2Base17From09Slice10 : bstSlice 17 2 25 28 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base17From09Slice10

theorem bstPart2Base17From09 : bstPart 17 2 9 28 := by
  intro t tm k km
  obtain ⟨tl,th⟩ := mem_Ico.mp tm
  obtain ⟨kl,kh⟩ := mem_Ico.mp (mem_filter.mp km).1
  by_cases hit0 : t < 10 ∧ k < 73
  · exact bstPart2Base17From09Slice0 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit1 : t < 10
  · exact bstPart2Base17From09Slice1 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit2 : t < 11 ∧ k < 103
  · exact bstPart2Base17From09Slice2 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit3 : t < 11
  · exact bstPart2Base17From09Slice3 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit4 : t < 12
  · exact bstPart2Base17From09Slice4 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit5 : t < 13
  · exact bstPart2Base17From09Slice5 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit6 : t < 14
  · exact bstPart2Base17From09Slice6 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit7 : t < 17
  · exact bstPart2Base17From09Slice7 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit8 : t < 21
  · exact bstPart2Base17From09Slice8 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit9 : t < 25
  · exact bstPart2Base17From09Slice9 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  exact bstPart2Base17From09Slice10 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)

#print axioms bstPart2Base17From09

end FiveSeedForest
