import Silene53Transfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

def sliA : SliEntry := ((4,2,2,2,3),[[7,31,67,127,151,157,271,607,631,3391]])

def sliB : SliEntry := ((4,2,2,2,3),[[7,31,67,127,151,157,211,631,1087,3391]])

def sliC : SliEntry := ((4,2,2,2,3),[[7,31,67,127,151,157,271,607,967,3391]])

def sliD : SliEntry := ((4,2,2,2,3),[[7,31,67,127,151,157,241,607,631,967,3391,8191]])

def sliE : SliEntry := ((4,2,2,2,3),[[7,31,67,127,151,157,211,967,1087,3343,3391,8191]])

def sliF : SliEntry := ((4,2,2,2,3),[[7,31,43,127,157,271,967,1087,3343,3391,4027,8191,10111]])

def sliG : SliEntry := ((4,4,3,1,1),[[7,31,37,43,67,127,151,157,271,1087,3391,5167,8191],[7,31,37,43,67,127,151,157,271,1087,3343,3391,8191],[7,31,37,43,67,127,157,241,271,607,1087,1801,3343,8191]])

def sliH : SliEntry := ((4,5,1,1,2),[[7,31,127,151,157,271,373,631,967,1087,2311,3391,8191]])

def sliI : SliEntry := ((5,3,2,0,3),[[7,31,37,43,67,127,151,157,271,631,967,1087,8191,10111]])

def sliCases : List SliEntry := [sliA,sliB,sliC,sliD,sliE,sliF,sliG,sliH,sliI]

/-- Every original high mask above the threshold contains a listed
submask for the very same charge vector. -/
theorem sli_cover : ∀ z ∈ sgoHighGroups, 4 ≤ z.1.1 → ∀ A ∈ z.2,
    ∃ y ∈ sliCases, y.1 = z.1 ∧ ∃ B ∈ y.2, ∀ q ∈ B, q ∈ A := by
  decide +kernel

theorem sli_ready_a : sliReady sliA := by
  unfold sliReady
  decide +kernel

theorem sli_ready_b : sliReady sliB := by
  unfold sliReady
  decide +kernel

theorem sli_ready_c : sliReady sliC := by
  unfold sliReady
  decide +kernel

theorem sli_ready_d : sliReady sliD := by
  unfold sliReady
  decide +kernel

theorem sli_ready_e : sliReady sliE := by
  unfold sliReady
  decide +kernel

theorem sli_ready_f : sliReady sliF := by
  unfold sliReady
  decide +kernel

theorem sli_ready_g : sliReady sliG := by
  unfold sliReady
  decide +kernel

theorem sli_ready_h : sliReady sliH := by
  unfold sliReady
  decide +kernel

theorem sli_ready_i : sliReady sliI := by
  unfold sliReady
  decide +kernel

theorem sli_ready : ∀ z ∈ sliCases, sliReady z := by
  simp only [sliCases, List.forall_mem_cons]
  exact ⟨sli_ready_a, sli_ready_b, sli_ready_c, sli_ready_d, sli_ready_e,
    sli_ready_f, sli_ready_g, sli_ready_h, sli_ready_i, by simp⟩

#print axioms sli_cover
#print axioms sli_ready_a
#print axioms sli_ready_b
#print axioms sli_ready_c
#print axioms sli_ready_d
#print axioms sli_ready_e
#print axioms sli_ready_f
#print axioms sli_ready_g
#print axioms sli_ready_h
#print axioms sli_ready_i
#print axioms sli_ready

end FiveSeedForest
