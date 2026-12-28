import Statice53Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

def stxTest (p : ℕ) : Prop :=
  p < 22000 → p+1 ∣ stxB → p = 1 ∨
    (p ∣ stxP ∧ p ∈ stxKeys) ∨ (∃ d ∈ stxDivs, 2 ≤ d ∧ d < p ∧ d ∣ p)

instance stxTestDec (p : ℕ) : Decidable (stxTest p) := by
  unfold stxTest
  infer_instance

abbrev stxRows (i : ℕ) : Prop :=
  ∀ j ∈ List.range 32, ∀ k ∈ List.range 29,
    stxTest (6*(928*i+29*j+k)+1)

theorem stx_rows0 : stxRows 0 := by decide +kernel
theorem stx_rows1 : stxRows 1 := by decide +kernel
theorem stx_rows2 : stxRows 2 := by decide +kernel
theorem stx_rows3 : stxRows 3 := by decide +kernel

theorem stx_rows {i : ℕ} (hi : i < 4) : stxRows i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with e|e|e|e
  · rw [e]; exact stx_rows0
  · rw [e]; exact stx_rows1
  · rw [e]; exact stx_rows2
  rw [e]; exact stx_rows3

theorem stx_table {p : ℕ} (pr : p.Prime) (small : p < 22000) (mod : p%6 = 1)
    (hit : p+1 ∣ stxB) : p ∈ stxKeys := by
  let i := p / 5568
  let j := p / 174 % 32
  let k := p / 6 % 29
  have row := stx_rows (show i < 4 by unfold i; omega)
    j (List.mem_range.mpr (by unfold j; omega)) k (List.mem_range.mpr (by unfold k; omega))
  have eq : 6*(928*i+29*j+k)+1 = p := by unfold i j k; omega
  rw [eq] at row
  rcases row small hit with one|⟨_, mem⟩|⟨d, _, two, lt, dv⟩
  · exact (pr.ne_one one).elim
  · exact mem
  exact (Nat.not_prime_of_dvd_of_lt dv two lt pr).elim

#print axioms stx_rows0
#print axioms stx_rows1
#print axioms stx_rows2
#print axioms stx_rows3
#print axioms stx_rows
#print axioms stx_table

end FiveSeedForest
