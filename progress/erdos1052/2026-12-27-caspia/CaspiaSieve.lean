import CarnelianComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




-- Only test proper divisors. In particular, a listed prime survives its own test.
def cspDivisors : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

def cspSieve (q : ℕ) : Bool :=
  cspDivisors.all fun p => decide (q % p ≠ 0 ∨ q ≤ p)

theorem csp_sieve {q : ℕ} (qp : q.Prime) : cspSieve q = true := by
  have lower : ∀ p ∈ cspDivisors, 1 < p := by decide
  apply List.all_eq_true.mpr
  intro p pm
  apply decide_eq_true
  by_cases hit : q % p = 0
  · have eq := ((Nat.dvd_prime qp).mp (Nat.dvd_of_mod_eq_zero hit)).resolve_left
      (ne_of_gt (lower p pm))
    exact Or.inr eq.ge
  exact Or.inl hit

#print axioms csp_sieve

end FiveSeedForest
