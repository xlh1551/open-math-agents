import Myrtle53Data

namespace FiveSeedForest

set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

/-- Only shifts dividing the product bound need to be checked. A rejected
candidate other than 1, 7 or 31 has a certified proper divisor. -/
def myxTest (p : ℕ) : Prop :=
  p < 58000 → p+1 ∣ myxB → p = 1 ∨ p = 7 ∨ p = 31 ∨
    (p ∣ myxP ∧ p ∈ myxKeys) ∨ (∃ d ∈ myxDivs, 2 ≤ d ∧ d < p ∧ d ∣ p)

instance myxTestDec (p : ℕ) : Decidable (myxTest p) := by
  unfold myxTest
  infer_instance

abbrev myxRows (i : ℕ) : Prop :=
  ∀ j ∈ List.range 32, ∀ k ∈ List.range 38,
    myxTest (6*(1216*i+38*j+k)+1)

theorem myx_rows0 : myxRows 0 := by decide +kernel
theorem myx_rows1 : myxRows 1 := by decide +kernel
theorem myx_rows2 : myxRows 2 := by decide +kernel
theorem myx_rows3 : myxRows 3 := by decide +kernel
theorem myx_rows4 : myxRows 4 := by decide +kernel
theorem myx_rows5 : myxRows 5 := by decide +kernel
theorem myx_rows6 : myxRows 6 := by decide +kernel
theorem myx_rows7 : myxRows 7 := by decide +kernel

theorem myx_rows {i : ℕ} (hi : i < 8) : myxRows i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    e|e|e|e|e|e|e|e
  · rw [e]; exact myx_rows0
  · rw [e]; exact myx_rows1
  · rw [e]; exact myx_rows2
  · rw [e]; exact myx_rows3
  · rw [e]; exact myx_rows4
  · rw [e]; exact myx_rows5
  · rw [e]; exact myx_rows6
  rw [e]; exact myx_rows7

theorem myx_table {p : ℕ} (pr : p.Prime) (small : p < 58000) (mod : p%6 = 1)
    (seven : p ≠ 7) (thirty : p ≠ 31) (hit : p+1 ∣ myxB) : p ∈ myxKeys := by
  let i := p / 7296
  let j := p / 228 % 32
  let k := p / 6 % 38
  have row := myx_rows (show i < 8 by unfold i; omega)
    j (List.mem_range.mpr (by unfold j; omega)) k (List.mem_range.mpr (by unfold k; omega))
  have eq : 6*(1216*i+38*j+k)+1 = p := by unfold i j k; omega
  rw [eq] at row
  rcases row small hit with one|a|b|⟨_, mem⟩|⟨d, _, two, lt, dv⟩
  · exact (pr.ne_one one).elim
  · exact (seven a).elim
  · exact (thirty b).elim
  · exact mem
  exact (Nat.not_prime_of_dvd_of_lt dv two lt pr).elim

#print axioms myx_rows0
#print axioms myx_rows1
#print axioms myx_rows2
#print axioms myx_rows3
#print axioms myx_rows4
#print axioms myx_rows5
#print axioms myx_rows6
#print axioms myx_rows7
#print axioms myx_rows
#print axioms myx_table

end FiveSeedForest
