import Bluestar53Part1Base17From09

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem bstPart1Base17From10Slice0 : bstSlice 17 1 10 11 3 41 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From10Slice0

theorem bstPart1Base17From10Slice1 : bstSlice 17 1 10 11 41 109 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From10Slice1

theorem bstPart1Base17From10Slice2 : bstSlice 17 1 10 11 109 193 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From10Slice2

theorem bstPart1Base17From10Slice3 : bstSlice 17 1 10 11 193 293 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From10Slice3

theorem bstPart1Base17From10Slice4 : bstSlice 17 1 10 11 293 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From10Slice4

theorem bstPart1Base17From10Slice5 : bstSlice 17 1 11 12 3 67 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From10Slice5

theorem bstPart1Base17From10Slice6 : bstSlice 17 1 11 12 67 157 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From10Slice6

theorem bstPart1Base17From10Slice7 : bstSlice 17 1 11 12 157 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base17From10Slice7

theorem bstPart1Base17From10 : bstPart 17 1 10 12 := by
  intro t tm k km
  obtain ⟨tl,th⟩ := mem_Ico.mp tm
  obtain ⟨kl,kh⟩ := mem_Ico.mp (mem_filter.mp km).1
  by_cases hit0 : t < 11 ∧ k < 41
  · exact bstPart1Base17From10Slice0 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit1 : t < 11 ∧ k < 109
  · exact bstPart1Base17From10Slice1 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit2 : t < 11 ∧ k < 193
  · exact bstPart1Base17From10Slice2 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit3 : t < 11 ∧ k < 293
  · exact bstPart1Base17From10Slice3 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit4 : t < 11
  · exact bstPart1Base17From10Slice4 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit5 : t < 12 ∧ k < 67
  · exact bstPart1Base17From10Slice5 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit6 : t < 12 ∧ k < 157
  · exact bstPart1Base17From10Slice6 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  exact bstPart1Base17From10Slice7 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)

#print axioms bstPart1Base17From10

end FiveSeedForest
