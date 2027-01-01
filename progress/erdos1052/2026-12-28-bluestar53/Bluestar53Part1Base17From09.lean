import Bluestar53Part1Base11From12

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem bstPart1Base17From09Slice0 : bstSlice 17 1 9 10 3 59 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From09Slice0

theorem bstPart1Base17From09Slice1 : bstSlice 17 1 9 10 59 109 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From09Slice1

theorem bstPart1Base17From09Slice2 : bstSlice 17 1 9 10 109 191 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From09Slice2

theorem bstPart1Base17From09Slice3 : bstSlice 17 1 9 10 191 281 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From09Slice3

theorem bstPart1Base17From09Slice4 : bstSlice 17 1 9 10 281 397 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From09Slice4

theorem bstPart1Base17From09Slice5 : bstSlice 17 1 9 10 397 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From09Slice5

theorem bstPart1Base17From09 : bstPart 17 1 9 10 := by
  intro t tm k km
  obtain ⟨tl,th⟩ := mem_Ico.mp tm
  obtain ⟨kl,kh⟩ := mem_Ico.mp (mem_filter.mp km).1
  by_cases hit0 : t < 10 ∧ k < 59
  · exact bstPart1Base17From09Slice0 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit1 : t < 10 ∧ k < 109
  · exact bstPart1Base17From09Slice1 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit2 : t < 10 ∧ k < 191
  · exact bstPart1Base17From09Slice2 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit3 : t < 10 ∧ k < 281
  · exact bstPart1Base17From09Slice3 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit4 : t < 10 ∧ k < 397
  · exact bstPart1Base17From09Slice4 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  exact bstPart1Base17From09Slice5 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)

#print axioms bstPart1Base17From09

end FiveSeedForest
