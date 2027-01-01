import Bluestar53Part1Base79From12

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem bstPart2Base11From12Slice0 : bstSlice 11 2 12 13 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base11From12Slice0

theorem bstPart2Base11From12Slice1 : bstSlice 11 2 13 15 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base11From12Slice1

theorem bstPart2Base11From12Slice2 : bstSlice 11 2 15 19 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base11From12Slice2

theorem bstPart2Base11From12Slice3 : bstSlice 11 2 19 23 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base11From12Slice3

theorem bstPart2Base11From12Slice4 : bstSlice 11 2 23 27 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base11From12Slice4

theorem bstPart2Base11From12Slice5 : bstSlice 11 2 27 28 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart2Base11From12Slice5

theorem bstPart2Base11From12 : bstPart 11 2 12 28 := by
  intro t tm k km
  obtain ⟨tl,th⟩ := mem_Ico.mp tm
  obtain ⟨kl,kh⟩ := mem_Ico.mp (mem_filter.mp km).1
  by_cases hit0 : t < 13
  · exact bstPart2Base11From12Slice0 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit1 : t < 15
  · exact bstPart2Base11From12Slice1 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit2 : t < 19
  · exact bstPart2Base11From12Slice2 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit3 : t < 23
  · exact bstPart2Base11From12Slice3 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit4 : t < 27
  · exact bstPart2Base11From12Slice4 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  exact bstPart2Base11From12Slice5 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)

#print axioms bstPart2Base11From12

end FiveSeedForest
