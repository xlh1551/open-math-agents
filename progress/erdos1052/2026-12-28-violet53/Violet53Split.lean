import Violet53Start

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S W K L A Z H : Finset ℕ} {b : Bool}

/-- A residual search has ordinary vertices outside the mandatory
keys and an available set bounding all odd factors of its shifts. -/
def vltReady (n : ℕ) (S W A : Finset ℕ) : Prop :=
  W ⊆ (ordinary n S).erase 3 ∧ Disjoint W (tulKeys false) ∧ vncRoom W A

theorem vlt_initial (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S K)
    (cap : valCap b L H) (sub : K ⊆ H) (sel : L = tulKeys b)
    (allow : valZ L K ⊆ Z) :
    vltReady n S (K \ L) ((K ∩ L) ∪ Z) := by
  refine ⟨sdiff_subset.trans C.1, disjoint_left.mpr ?_, vlt_start D shape C cap sub allow⟩
  intro q qm hit
  have inc : tulKeys false ⊆ tulKeys b := by cases b <;> decide
  exact (mem_sdiff.mp qm).2 (sel.symm ▸ inc hit)

/-- Initialize both sides of a closed split with complementary
selections and complementary budgets. Unspent labels are harmless. -/
theorem vlt_split (D : Data n S) (shape : S = crlLabels 53)
    (sub : K ⊆ anchorForest n S) (C : chrClosed n S K)
    (V : chrClosed n S (anchorForest n S \ K))
    (vector : chvVector (sourceForest n S 2) 53 = tmxH50.1)
    (sel : lotChosen n S = tulKeys b) :
    let L := lotChosen n S
    let X := K ∩ L
    let Z := valZ L K
    vltReady n S (K \ L) (X ∪ Z) ∧
    vltReady n S ((anchorForest n S \ K) \ L) ((L \ X) ∪ (valBudget b \ Z)) := by
  intro L X Z
  have cap : valCap b L (anchorForest n S) := ulm_cap b vector sel
  refine ⟨vlt_initial D shape C cap sub sel (Subset.refl Z), ?_⟩
  have other := vlt_initial D shape V cap sdiff_subset sel (vlt_complement cap sub)
  unfold L at other
  rw [tus_residual] at other
  exact other

#print axioms vlt_initial
#print axioms vlt_split

end FiveSeedForest
