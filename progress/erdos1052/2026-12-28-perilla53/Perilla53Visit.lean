import Perilla53Scan

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

/-- The unrestricted evaluator remains available for arbitrary factor
lists which fail the residue check. -/
def prlAll (test : ℕ → ℕ → Bool) (lo top c : ℕ) (V : List ℕ) : Bool :=
  if prlGuard V then
    (List.range c).all fun a =>
      let i := a+1
      top.blt (2^i) || prlGen (test i) lo top (Nat.log2 top+1) (2^i) V
  else oxsAll test lo top c V

theorem prl_all {test : ℕ → ℕ → Bool} {V : List ℕ} (sorted : V.Pairwise (· ≤ ·))
    (accept : ∀ i x, x%3 ≠ 2 → test i x = true) (lo top c : ℕ) :
    prlAll test lo top c V = oxsAll test lo top c V := by
  unfold prlAll
  by_cases checked : prlGuard V = true
  · rw [if_pos checked]
    have room : top < 2^(Nat.log2 top+1) := by
      by_cases nz : top = 0
      · subst top
        exact Nat.two_pow_pos _
      exact lt_of_not_ge fun le => (Nat.not_succ_le_self _) ((Nat.le_log2 nz).mpr le)
    unfold oxsAll
    congr 1
    funext a
    exact congrArg (fun v => top.blt (2^(a+1)) || v)
      (prl_gen (lo := lo) (f := Nat.log2 top+1) sorted (prl_guard checked) (accept (a+1))
        (room.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (a+1)))))
  rw [if_neg checked]

def prlTest (go : OrrSearch) (j u v : ℕ) (J : List ℕ) (i x : ℕ) : Bool :=
  Bool.not (paeFilter false x) || Bool.not (pnxFermat (x-1)) ||
    orrChild go j u v J (x-1) i

def prlVisit (go : OrrSearch) (j u v : ℕ) (J : List ℕ) : OrrVisit :=
  fun lo top c => prlAll (prlTest go j u v J) lo top c (oxsPrimes J)

/-- Every candidate reaching the primality test is two modulo six.
The shortcut therefore preserves the full high continuation. -/
theorem prl_visit (go : OrrSearch) (j u v : ℕ) (J : List ℕ) :
    prlVisit go j u v J = paeVisit false pnxFermat go j u v J := by
  have accept : ∀ i x, x%3 ≠ 2 → prlTest go j u v J i x = true := by
    intro i x bad
    have miss : x%6 ≠ 2 := by omega
    simp [prlTest, paeFilter, miss]
  funext lo top c
  exact prl_all (oxs_sorted J) accept lo top c

#print axioms prl_all
#print axioms prl_visit

end FiveSeedForest
