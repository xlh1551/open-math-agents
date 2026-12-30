import Amaranth53Minor2

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem amr_checks : alyChecks aln35Base aln44Base aln35Table aln44Table := by
  refine ⟨?_, ?_, ?_⟩
  · intro s lt
    have alts : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases alts with rfl | rfl | rfl | rfl
    · exact amrPlain0
    · exact amrPlain1
    · exact amrPlain2
    · exact amrPlain3
  · intro s lt
    have alts : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
    rcases alts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact amrMajor0
    · exact amrMajor1
    · exact amrMajor2
    · exact amrMajor3
    · exact amrMajor4
    · exact amrMajor5
    · exact amrMajor6
    · exact amrMajor7
  · intro s lt
    have alts : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases alts with rfl | rfl | rfl
    · exact amrMinor0
    · exact amrMinor1
    · exact amrMinor2

#print axioms amr_checks

end FiveSeedForest
