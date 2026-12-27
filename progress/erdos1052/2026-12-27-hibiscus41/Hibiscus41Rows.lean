import Hibiscus41Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def hbsDivs : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 173, 179, 181]

def hbsTest (b q : ℕ) : Prop :=
  q < 36000 → q+1 ∣ hbsB → q = 1 ∨
  (q ∣ hbsP ∧ q ∈ hbsBucket b) ∨ (∃ d ∈ hbsDivs, 2 ≤ d ∧ d < q ∧ d ∣ q)

instance hbsTestDec (b q : ℕ) : Decidable (hbsTest b q) := by
  unfold hbsTest
  infer_instance

abbrev hbsRows (i : ℕ) : Prop :=
  ∀ j ∈ List.range 8, ∀ k ∈ List.range 94,
    hbsTest (8*i+j) (6*(94*(8*i+j)+k)+1)

theorem hbs_rows0 : hbsRows 0 := by decide +kernel
theorem hbs_rows1 : hbsRows 1 := by decide +kernel
theorem hbs_rows2 : hbsRows 2 := by decide +kernel
theorem hbs_rows3 : hbsRows 3 := by decide +kernel
theorem hbs_rows4 : hbsRows 4 := by decide +kernel
theorem hbs_rows5 : hbsRows 5 := by decide +kernel
theorem hbs_rows6 : hbsRows 6 := by decide +kernel
theorem hbs_rows7 : hbsRows 7 := by decide +kernel

theorem hbs_rows {i : ℕ} (hi : i < 8) : hbsRows i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    e|e|e|e|e|e|e|e
  · rw [e]; exact hbs_rows0
  · rw [e]; exact hbs_rows1
  · rw [e]; exact hbs_rows2
  · rw [e]; exact hbs_rows3
  · rw [e]; exact hbs_rows4
  · rw [e]; exact hbs_rows5
  · rw [e]; exact hbs_rows6
  rw [e]; exact hbs_rows7

theorem hbs_table {q : ℕ} (pr : q.Prime) (small : q < 36000) (mod : q%6 = 1)
    (hit : q+1 ∣ hbsB) : q ∈ hbsKeys := by
  let i := q / 4512
  let j := q / 564 % 8
  let k := q / 6 % 94
  have row := hbs_rows (show i < 8 by unfold i; omega)
    j (List.mem_range.mpr (by unfold j; omega)) k (List.mem_range.mpr (by unfold k; omega))
  have eq : 6*(94*(8*i+j)+k)+1 = q := by unfold i j k; omega
  rw [eq] at row
  rcases row small hit with e|⟨_, h⟩|⟨d, _, two, lt, dv⟩
  · exact False.elim (pr.ne_one e)
  · exact List.mem_flatMap.mpr ⟨8*i+j, List.mem_range.mpr (by unfold i j; omega), h⟩
  exact False.elim (Nat.not_prime_of_dvd_of_lt dv two lt pr)

#print axioms hbs_rows0
#print axioms hbs_rows1
#print axioms hbs_rows2
#print axioms hbs_rows3
#print axioms hbs_rows4
#print axioms hbs_rows5
#print axioms hbs_rows6
#print axioms hbs_rows7
#print axioms hbs_rows
#print axioms hbs_table

end FiveSeedForest
