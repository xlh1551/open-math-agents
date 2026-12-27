import FlaxData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def flxDivs : List ℕ := [
  5,7,11,13,17,19,23,29,31,41,37,47,43,59,61,53,73,71,79,137,67,89,101,103,83,
  97,109,113,163,149,107,127,173,151,131,139,167,197,179,199,257,233,263,181,157,
  227,223,229,239,269,191,317,307,293,241,211,193,277,349,251,359,281,353,313,
  373,383,311,379]

def flxTest (b q : ℕ) : Prop :=
  q < 160000 → q+1 ∣ flxB → q = 1 ∨ q = 31 ∨
  (q ∣ flxP ∧ q ∈ flxBucket b) ∨ (∃ d ∈ flxDivs, 2 ≤ d ∧ d < q ∧ d ∣ q)

instance flxTestDec (b q : ℕ) : Decidable (flxTest b q) := by
  unfold flxTest
  infer_instance

abbrev flxRows (i : ℕ) : Prop :=
  ∀ j ∈ List.range 8, ∀ k ∈ List.range 417,
    flxTest (8*i+j) (6*(417*(8*i+j)+k)+1)

theorem flx_rows0 : flxRows 0 := by decide +kernel
theorem flx_rows1 : flxRows 1 := by decide +kernel
theorem flx_rows2 : flxRows 2 := by decide +kernel
theorem flx_rows3 : flxRows 3 := by decide +kernel
theorem flx_rows4 : flxRows 4 := by decide +kernel
theorem flx_rows5 : flxRows 5 := by decide +kernel
theorem flx_rows6 : flxRows 6 := by decide +kernel
theorem flx_rows7 : flxRows 7 := by decide +kernel

theorem flx_rows {i : ℕ} (hi : i < 8) : flxRows i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    e|e|e|e|e|e|e|e
  · rw [e]; exact flx_rows0
  · rw [e]; exact flx_rows1
  · rw [e]; exact flx_rows2
  · rw [e]; exact flx_rows3
  · rw [e]; exact flx_rows4
  · rw [e]; exact flx_rows5
  · rw [e]; exact flx_rows6
  rw [e]; exact flx_rows7

theorem flx_table {q : ℕ} (pr : q.Prime) (small : q < 160000) (mod : q%6 = 1)
    (ne : q ≠ 31) (hit : q+1 ∣ flxB) : q ∈ flxKeys := by
  let i := q / 20016
  let j := q / 2502 % 8
  let k := q / 6 % 417
  have row := flx_rows (show i < 8 by unfold i; omega)
    j (List.mem_range.mpr (by unfold j; omega)) k (List.mem_range.mpr (by unfold k; omega))
  have eq : 6*(417*(8*i+j)+k)+1 = q := by unfold i j k; omega
  rw [eq] at row
  rcases row small hit with e|e|⟨_, h⟩|⟨d, _, two, lt, dv⟩
  · exact False.elim (pr.ne_one e)
  · exact False.elim (ne e)
  · exact List.mem_flatMap.mpr ⟨8*i+j, List.mem_range.mpr (by unfold i j; omega), h⟩
  exact False.elim (Nat.not_prime_of_dvd_of_lt dv two lt pr)

#print axioms flx_rows0
#print axioms flx_rows1
#print axioms flx_rows2
#print axioms flx_rows3
#print axioms flx_rows4
#print axioms flx_rows5
#print axioms flx_rows6
#print axioms flx_rows7
#print axioms flx_rows
#print axioms flx_table

end FiveSeedForest
