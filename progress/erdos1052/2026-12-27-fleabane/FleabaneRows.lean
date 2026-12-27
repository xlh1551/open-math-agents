import FleabaneData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

abbrev flbRows (i : ℕ) : Prop :=
  ∀ j ∈ List.range 8, ∀ q ∈ flxBucket (8*i+j), flbRow q

theorem flb_rows0 : flbRows 0 := by decide +kernel
theorem flb_rows1 : flbRows 1 := by decide +kernel
theorem flb_rows2 : flbRows 2 := by decide +kernel
theorem flb_rows3 : flbRows 3 := by decide +kernel
theorem flb_rows4 : flbRows 4 := by decide +kernel
theorem flb_rows5 : flbRows 5 := by decide +kernel
theorem flb_rows6 : flbRows 6 := by decide +kernel
theorem flb_rows7 : flbRows 7 := by decide +kernel

theorem flb_rows {q : ℕ} (hit : q ∈ flxKeys) : flbRow q := by
  obtain ⟨b, bm, qm⟩ := List.mem_flatMap.mp hit
  have hi := List.mem_range.mp bm
  have test (i : ℕ) (lt : i < 8) : flbRows i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      e|e|e|e|e|e|e|e
    · rw [e]; exact flb_rows0
    · rw [e]; exact flb_rows1
    · rw [e]; exact flb_rows2
    · rw [e]; exact flb_rows3
    · rw [e]; exact flb_rows4
    · rw [e]; exact flb_rows5
    · rw [e]; exact flb_rows6
    rw [e]; exact flb_rows7
  have row := test (b/8) (by omega) (b%8) (List.mem_range.mpr (by omega))
  rw [show 8*(b/8)+b%8 = b by omega] at row
  exact row q qm

theorem flb_pair : 1 ≤ flbW 6277 * (flbLow 43 * flbLow 73) := by decide +kernel

variable {n p r : ℕ} {S W : Finset ℕ}

/-- A proper least prime factor of a witness must be an ordinary child
and hence 1 modulo 6. The short test excludes all such factors. -/
theorem flb_child (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (rm : r ∈ W) (dv : p ∣ r+1) (cert : flbChild p) : p ∈ W := by
  obtain ⟨two, cap, avoid, sieve⟩ := cert
  have pr := Nat.minFac_prime (show p ≠ 1 by omega)
  have hit := Nat.minFac_dvd p
  have out : p.minFac ∉ insert 2 S := by
    intro bad
    rw [shape] at bad
    exact avoid p.minFac (by simpa [crlLabels] using bad) hit
  obtain ⟨ne, miss⟩ := not_or.mp (fun h => out (mem_insert.mpr h))
  have mem := chr_child D C rm pr ne miss (hit.trans dv)
  by_cases same : p.minFac = p
  · rwa [same] at mem
  have np : ¬p.Prime := fun h => same h.minFac_eq
  have sq := Nat.minFac_sq_le_self (show 0 < p by omega) np
  have small : p.minFac < 280 := by
    by_contra! big
    have high := (Nat.pow_le_pow_left big 2).trans sq
    omega
  have rem := (ced_spec D (C.1 mem)).2
  have lt := lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < p) hit) same
  have test := sieve (p.minFac/6) (List.mem_range.mpr (by omega))
  rw [show 6*(p.minFac/6)+1 = p.minFac by omega] at test
  exact False.elim (test pr.one_lt lt hit)

#print axioms flb_rows0
#print axioms flb_rows1
#print axioms flb_rows2
#print axioms flb_rows3
#print axioms flb_rows4
#print axioms flb_rows5
#print axioms flb_rows6
#print axioms flb_rows7
#print axioms flb_rows
#print axioms flb_pair
#print axioms flb_child

end FiveSeedForest
