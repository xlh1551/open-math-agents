import Violet53Split

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n m p : ℕ} {S W A : Finset ℕ}

/-- The odd prime factors consumed by one shift. -/
def vltSpent (m : ℕ) : Finset ℕ := (m+1).primeFactors.erase 2

theorem vlt_mem : p ∈ vltSpent m ↔ p ≠ 2 ∧ p.Prime ∧ p ∣ m+1 := by
  rw [vltSpent, mem_erase, Nat.mem_primeFactors]
  have nz : m+1 ≠ 0 := by omega
  tauto

theorem vlt_subset (room : vncRoom W A) (mm : m ∈ W)
    (least : ∀ q ∈ W, m ≤ q) (odd : Odd m) (big : 1 < m) : vltSpent m ⊆ A := by
  intro p pm
  obtain ⟨ne, pr, dv⟩ := vlt_mem.mp pm
  apply (room m mm p pr ne dv).1.resolve_left
  intro hit
  have both := (Nat.coprime_two_left.mpr (pr.odd_of_ne_two ne)).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp odd.add_one) dv
  have ge := Nat.le_of_dvd (Nat.succ_pos m) both
  have le := least p hit
  omega

theorem vlt_factor (room : vncRoom W A) (mm : m ∈ W) (odd : Odd m) :
    ∃ i : ℕ, 0 < i ∧ m+1 = 2^i * ∏ p ∈ vltSpent m, p := by
  have nz : m+1 ≠ 0 := Nat.succ_ne_zero m
  have two := even_iff_two_dvd.mp odd.add_one
  have tm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two, nz⟩
  refine ⟨(m+1).factorization 2, Nat.prime_two.factorization_pos_of_dvd nz two, ?_⟩
  have idn := Nat.prod_primeFactors_pow_factorization nz
  rw [←mul_prod_erase _ _ tm] at idn
  refine idn.trans (congrArg (2^(m+1).factorization 2 * ·) ?_)
  apply prod_congr rfl
  intro p pm
  obtain ⟨ne, pr, dv⟩ := vlt_mem.mp pm
  have pos := pr.factorization_pos_of_dvd nz dv
  have small : ¬2 ≤ (m+1).factorization p := by
    intro bound
    exact (room m mm p pr ne dv).2.1 ((pr.pow_dvd_iff_le_factorization nz).mpr bound)
  rw [show (m+1).factorization p = 1 by omega, pow_one]

/-- The next vertex becomes available. The odd factors it consumes
are removed, since each occurred only once in the old shifts. -/
theorem vlt_move (room : vncRoom W A) (mm : m ∈ W) :
    vncRoom (W.erase m) (insert m (A \ vltSpent m)) := by
  intro r rm p pr ne dv
  obtain ⟨miss, hit⟩ := mem_erase.mp rm
  obtain ⟨wherep, sqfree, unique⟩ := room r hit p pr ne dv
  refine ⟨?_, sqfree, fun t tm => unique t (mem_of_mem_erase tm)⟩
  by_cases eq : p = m
  · exact Or.inr (mem_insert.mpr (Or.inl eq))
  rcases wherep with inside | out
  · exact Or.inl (mem_erase.mpr ⟨eq,inside⟩)
  right
  refine mem_insert_of_mem (mem_sdiff.mpr ⟨out, ?_⟩)
  intro spent
  exact miss (unique m mm (vlt_mem.mp spent).2.2).symm

#print axioms vlt_mem
#print axioms vlt_subset
#print axioms vlt_factor
#print axioms vlt_move

end FiveSeedForest
