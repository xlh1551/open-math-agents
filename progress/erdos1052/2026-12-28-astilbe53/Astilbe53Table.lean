import Astilbe53Count

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 200000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {s t k j p : ℕ}

/-- Only a prime with a cube in the odd part is needed here.
The same height bound that limits the odd part also restricts
which primes to test at each base and level. -/
def atbPrimes (s t : ℕ) :=
  (Ico 3 64).filter fun k => k.Prime ∧ acnWeight s * 2^t * k^3 ≤ 511705088*1024

theorem atb_table : ∀ s ∈ crlLabels 53, ∀ t ∈ Ico (yrrLevel s) 28,
    ∀ k ∈ atbPrimes s t, ∀ p ∈ crlLabels 53, ∀ j ∈ Ico 1 3,
      let x := angResidue s (p^7) t
      (axpPow x (p^7) 18 (k^(j+1)) + axpPow x (p^7) 18 (k^j) + 2) % (p^7) ≠ 0 := by
  decide +kernel

#print axioms atb_table

theorem atb_exclude (sm : s ∈ crlLabels 53) (tm : t ∈ Ico (yrrLevel s) 28)
    (km : k ∈ atbPrimes s t) (pm : p ∈ crlLabels 53) (jm : j ∈ Ico 1 3) :
    ¬p^7 ∣ (s^(2^t))^(k^(j+1)) + (s^(2^t))^(k^j) + 2 := by
  intro dv
  let x := angResidue s (p^7) t
  have rep : x ≡ s^(2^t) [MOD p^7] := by
    dsimp only [x]
    rw [ang_residue]
    exact Nat.mod_modEq _ _
  obtain ⟨range,pr,_⟩ := mem_filter.mp km
  have small : k^3 < 2^18 := by
    have lo : k ≤ 63 := by have := (mem_Ico.mp range).2; omega
    exact (Nat.pow_le_pow_left lo 3).trans_lt (by decide)
  have congr (i : ℕ) (lo : i ≤ 3) :
      axpPow x (p^7) 18 (k^i) ≡ (s^(2^t))^(k^i) [MOD p^7] := by
    rw [axp_pow x (p^7) 18 _ ((Nat.pow_le_pow_right pr.pos lo).trans_lt small)]
    exact (Nat.mod_modEq _ _).trans (rep.pow _)
  have upper := (mem_Ico.mp jm).2
  have hit := (((congr (j+1) (by omega)).add (congr j upper.le)).add_right 2).trans
    (Nat.modEq_zero_iff_dvd.mpr dv)
  apply atb_table s sm t tm k km p pm j jm
  exact Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp hit)

#print axioms atb_exclude

end FiveSeedForest
