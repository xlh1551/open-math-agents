import Paeonia53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {p f k : ℕ}

/-- Binary powering at base 2, adapted from AdonisReject. The final
multiplier is either 1 or 2 depending on the low bit. -/
def pnxPow (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, k =>
    let t := pnxPow p f (k/2)
    (t*t*(k%2+1))%p

theorem pnx_pow (p : ℕ) (room : k < 2^f) : pnxPow p f k ≡ 2^k [MOD p] := by
  induction f generalizing k with
  | zero =>
    rw [pow_zero] at room
    rw [show k = 0 by omega, pnxPow, pow_zero]
  | succ f ih =>
    rw [pow_succ] at room
    have half := ih (k := k/2) (by omega)
    rw [pnxPow]
    apply (Nat.mod_modEq _ _).trans
    rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with even|odd
    · rw [even, zero_add, mul_one]
      simpa only [←pow_add, show k/2+k/2 = k by omega] using half.mul half
    rw [odd, show (1:ℕ)+1 = 2 by decide]
    have twice := (half.mul half).mul_right 2
    rw [←pow_add, ←pow_succ, show k/2+k/2+1 = k by omega] at twice
    exact twice

def pnxFermat (p : ℕ) : Bool := pnxPow p (Nat.log2 p+1) (p-1) % p == 1

/-- Every prime that can occur at a continuation step passes this test.
A composite passing it is left in the search. -/
theorem pnx_pass : paePass pnxFermat := by
  intro p big pr
  have room : p-1 < 2^(Nat.log2 p+1) := by
    apply (Nat.sub_le p 1).trans_lt
    exact lt_of_not_ge fun le => (Nat.not_succ_le_self _) ((Nat.le_log2 pr.ne_zero).mpr le)
  have cop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (pr.odd_of_ne_two (by omega))
  have congr := (pnx_pow p room).trans (Nat.ModEq.pow_card_sub_one_eq_one pr cop)
  change pnxPow p (Nat.log2 p+1) (p-1) % p = 1%p at congr
  rw [Nat.mod_eq_of_lt pr.one_lt] at congr
  exact beq_iff_eq.mpr congr

/-- A kernel evaluation across several bit lengths, including the base-2
pseudoprime 2047. -/
theorem pnx_examples :
    ([2047,22153,2147483647,2^61-1].all pnxFermat) = true ∧
    ([9,15,2^31,2^45].any pnxFermat) = false := by
  decide +kernel

#print axioms pnx_pow
#print axioms pnx_pass
#print axioms pnx_examples

end FiveSeedForest
