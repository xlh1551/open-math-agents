import Laurel53Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def lrsDivs : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 101, 103]

def lrsTest (b q : ℕ) : Prop :=
  q < 14000 → q+1 ∣ lrsB → q = 1 ∨
  (q ∣ lrsP ∧ q ∈ lrsBucket b) ∨ (∃ d ∈ lrsDivs, 2 ≤ d ∧ d < q ∧ d ∣ q)

instance lrsTestDec (b q : ℕ) : Decidable (lrsTest b q) := by
  unfold lrsTest
  infer_instance

abbrev lrsRows (i : ℕ) : Prop :=
  ∀ j ∈ List.range 8, ∀ k ∈ List.range 37,
    lrsTest (8*i+j) (6*(37*(8*i+j)+k)+1)

theorem lrs_rows0 : lrsRows 0 := by decide +kernel
theorem lrs_rows1 : lrsRows 1 := by decide +kernel
theorem lrs_rows2 : lrsRows 2 := by decide +kernel
theorem lrs_rows3 : lrsRows 3 := by decide +kernel
theorem lrs_rows4 : lrsRows 4 := by decide +kernel
theorem lrs_rows5 : lrsRows 5 := by decide +kernel
theorem lrs_rows6 : lrsRows 6 := by decide +kernel
theorem lrs_rows7 : lrsRows 7 := by decide +kernel

theorem lrs_rows {i : ℕ} (hi : i < 8) : lrsRows i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    e|e|e|e|e|e|e|e
  · rw [e]; exact lrs_rows0
  · rw [e]; exact lrs_rows1
  · rw [e]; exact lrs_rows2
  · rw [e]; exact lrs_rows3
  · rw [e]; exact lrs_rows4
  · rw [e]; exact lrs_rows5
  · rw [e]; exact lrs_rows6
  rw [e]; exact lrs_rows7

theorem lrs_table {q : ℕ} (pr : q.Prime) (small : q < 14000) (mod : q%6 = 1)
    (hit : q+1 ∣ lrsB) : q ∈ lrsKeys := by
  let i := q / 1776
  let j := q / 222 % 8
  let k := q / 6 % 37
  have row := lrs_rows (show i < 8 by unfold i; omega)
    j (List.mem_range.mpr (by unfold j; omega)) k (List.mem_range.mpr (by unfold k; omega))
  have eq : 6*(37*(8*i+j)+k)+1 = q := by unfold i j k; omega
  rw [eq] at row
  rcases row small hit with e|⟨_, h⟩|⟨d, _, two, lt, dv⟩
  · exact False.elim (pr.ne_one e)
  · exact List.mem_flatMap.mpr ⟨8*i+j, List.mem_range.mpr (by unfold i j; omega), h⟩
  exact False.elim (Nat.not_prime_of_dvd_of_lt dv two lt pr)

#print axioms lrs_rows0
#print axioms lrs_rows1
#print axioms lrs_rows2
#print axioms lrs_rows3
#print axioms lrs_rows4
#print axioms lrs_rows5
#print axioms lrs_rows6
#print axioms lrs_rows7
#print axioms lrs_rows
#print axioms lrs_table

end FiveSeedForest
