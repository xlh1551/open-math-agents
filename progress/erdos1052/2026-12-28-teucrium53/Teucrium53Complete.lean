import Teucrium53Mask

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def teuLow : List ChvVector :=
  [(0,1,6,1,5), (0,3,3,1,6), (1,1,6,3,2), (1,2,5,1,4)]

def teuHigh : List ChvVector :=
  [(0,1,5,1,6), (0,3,6,2,2), (0,4,4,0,5), (0,4,4,4,1),
   (0,5,3,2,3), (1,1,5,3,3), (1,2,5,1,4), (1,3,0,1,8),
   (1,4,2,1,5), (2,2,5,1,3), (2,4,2,3,2), (2,5,1,2,3)]

def teuDrop (b : Bool) := if b then teuLow else teuHigh

theorem teu_rows (b : Bool) : ∀ y ∈ sgoGroups b,
    (y.1 ∈ teuDrop b ∨ ¬(if b then 1 ≤ y.1.2.1 else y.1.2.2.2.2 ≤ 6)) →
    ∀ A ∈ y.2, teuCheck y.1 A = false := by
  cases b <;> decide +kernel

variable {n : ℕ} {S : Finset ℕ}

theorem teu_bound {b : Bool} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ha : b = true ↔ n.factorization 11 = 2) :
    let T := sourceForest n S 2
    chvVector T 53 ∉ teuDrop b ∧ (if b then 1 ≤ charge T 17 else charge T 79 ≤ 6) := by
  intro T
  let h := chvVector T 53
  obtain ⟨M, row, A, pick, ok, _⟩ := teu_select D large cost ha
  have no : ¬(h ∈ teuDrop b ∨ ¬(if b then 1 ≤ charge T 17 else charge T 79 ≤ 6)) :=
    fun bad => Bool.false_ne_true ((teu_rows b (h,M) row bad A pick).symm.trans ok)
  exact ⟨fun mem => no (Or.inl mem), Classical.byContradiction (fun bad => no (Or.inr bad))⟩

theorem teu_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    let T := sourceForest n S 2
    (n.factorization 11 = 2 → 1 ≤ charge T 17) ∧
    (n.factorization 11 ≠ 2 → charge T 79 ≤ 6) := by
  constructor
  · intro eq
    exact (teu_bound (b := true) D large cost (by simp [eq])).2
  intro ne
  exact (teu_bound (b := false) D large cost (by simp [ne])).2

#print axioms teu_rows
#print axioms teu_bound
#print axioms teu_complete

end FiveSeedForest
