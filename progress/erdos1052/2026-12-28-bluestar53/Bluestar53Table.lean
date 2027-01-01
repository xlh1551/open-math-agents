import Bluestar53Part2Base79From12

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem bst_base17 : bstPart 17 1 9 28 := by
  intro t tm
  obtain ⟨lo,hi⟩ := mem_Ico.mp tm
  by_cases first : t < 10
  · exact bstPart1Base17From09 t (mem_Ico.mpr ⟨lo,first⟩)
  by_cases second : t < 12
  · exact bstPart1Base17From10 t (mem_Ico.mpr ⟨by omega,second⟩)
  exact bstPart1Base17From12 t (mem_Ico.mpr ⟨by omega,hi⟩)

#print axioms bst_base17

theorem bst_table {s i : ℕ} (sm : s ∈ crlLabels 53) (im : i ∈ Ico 1 3) :
    bstPart s i (yrrLevel s) 28 := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp im
  simp only [crlLabels,mem_insert,mem_singleton] at sm
  interval_cases i
  · rcases sm with rfl|rfl|rfl|rfl|rfl
    · exact bstPart1Base11From12
    · exact bst_base17
    · exact bstPart1Base19From13
    · exact bstPart1Base53From18
    · exact bstPart1Base79From12
  · rcases sm with rfl|rfl|rfl|rfl|rfl
    · exact bstPart2Base11From12
    · exact bstPart2Base17From09
    · exact bstPart2Base19From13
    · exact bstPart2Base53From18
    · exact bstPart2Base79From12

#print axioms bst_table

end FiveSeedForest
