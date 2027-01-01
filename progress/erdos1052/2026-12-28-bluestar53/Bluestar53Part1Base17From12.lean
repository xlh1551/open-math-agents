import Bluestar53Part1Base17From10

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem bstPart1Base17From12Slice0 : bstSlice 17 1 12 13 3 67 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice0

theorem bstPart1Base17From12Slice1 : bstSlice 17 1 12 13 67 167 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice1

theorem bstPart1Base17From12Slice2 : bstSlice 17 1 12 13 167 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice2

theorem bstPart1Base17From12Slice3 : bstSlice 17 1 13 14 3 79 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice3

theorem bstPart1Base17From12Slice4 : bstSlice 17 1 13 14 79 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice4

theorem bstPart1Base17From12Slice5 : bstSlice 17 1 14 15 3 79 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice5

theorem bstPart1Base17From12Slice6 : bstSlice 17 1 14 15 79 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice6

theorem bstPart1Base17From12Slice7 : bstSlice 17 1 15 16 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice7

theorem bstPart1Base17From12Slice8 : bstSlice 17 1 16 18 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice8

theorem bstPart1Base17From12Slice9 : bstSlice 17 1 18 22 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice9

theorem bstPart1Base17From12Slice10 : bstSlice 17 1 22 26 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice10

theorem bstPart1Base17From12Slice11 : bstSlice 17 1 26 28 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From12Slice11

theorem bstPart1Base17From12 : bstPart 17 1 12 28 := by
  intro t tm k km
  obtain ⟨tl,th⟩ := mem_Ico.mp tm
  obtain ⟨kl,kh⟩ := mem_Ico.mp (mem_filter.mp km).1
  by_cases hit0 : t < 13 ∧ k < 67
  · exact bstPart1Base17From12Slice0 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit1 : t < 13 ∧ k < 167
  · exact bstPart1Base17From12Slice1 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit2 : t < 13
  · exact bstPart1Base17From12Slice2 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit3 : t < 14 ∧ k < 79
  · exact bstPart1Base17From12Slice3 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit4 : t < 14
  · exact bstPart1Base17From12Slice4 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit5 : t < 15 ∧ k < 79
  · exact bstPart1Base17From12Slice5 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit6 : t < 15
  · exact bstPart1Base17From12Slice6 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit7 : t < 16
  · exact bstPart1Base17From12Slice7 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit8 : t < 18
  · exact bstPart1Base17From12Slice8 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit9 : t < 22
  · exact bstPart1Base17From12Slice9 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit10 : t < 26
  · exact bstPart1Base17From12Slice10 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  exact bstPart1Base17From12Slice11 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)

#print axioms bstPart1Base17From12

end FiveSeedForest
