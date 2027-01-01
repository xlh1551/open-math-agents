import Bluestar53Part1Base53From18

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem bstPart1Base79From12Slice0 : bstSlice 79 1 12 13 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base79From12Slice0

theorem bstPart1Base79From12Slice1 : bstSlice 79 1 13 14 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base79From12Slice1

theorem bstPart1Base79From12Slice2 : bstSlice 79 1 14 16 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base79From12Slice2

theorem bstPart1Base79From12Slice3 : bstSlice 79 1 16 20 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base79From12Slice3

theorem bstPart1Base79From12Slice4 : bstSlice 79 1 20 24 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base79From12Slice4

theorem bstPart1Base79From12Slice5 : bstSlice 79 1 24 28 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base79From12Slice5

theorem bstPart1Base79From12 : bstPart 79 1 12 28 := by
  intro t tm k km
  obtain ⟨tl,th⟩ := mem_Ico.mp tm
  obtain ⟨kl,kh⟩ := mem_Ico.mp (mem_filter.mp km).1
  by_cases hit0 : t < 13
  · exact bstPart1Base79From12Slice0 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit1 : t < 14
  · exact bstPart1Base79From12Slice1 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit2 : t < 16
  · exact bstPart1Base79From12Slice2 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit3 : t < 20
  · exact bstPart1Base79From12Slice3 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit4 : t < 24
  · exact bstPart1Base79From12Slice4 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  exact bstPart1Base79From12Slice5 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)

#print axioms bstPart1Base79From12

end FiveSeedForest
