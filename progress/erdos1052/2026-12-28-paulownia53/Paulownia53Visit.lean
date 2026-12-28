import Paulownia53Scan

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

/-- On an arbitrary input fall back to the original list unless its
first entry is 11. In particular, no ordering assumption on J is needed. -/
def pwlDrop : List ℕ → List ℕ
  | [] => []
  | q::V => if q = 11 then V else q::V

theorem pwl_drop {V : List ℕ} (sorted : V.Pairwise (· ≤ ·))
    {test : ℕ → Bool} (accept : ∀ x, 11 ∣ x → test x = true) (lo top i : ℕ) :
    oxsGen test lo top (Nat.log2 top+1) (2^i) (pwlDrop V) =
      oxsGen test lo top (Nat.log2 top+1) (2^i) V := by
  cases V with
  | nil => rfl
  | cons q V =>
    by_cases eq : q = 11
    · subst q
      have room : top < 2^(Nat.log2 top+1) := by
        by_cases nz : top = 0
        · subst top
          exact Nat.two_pow_pos _
        exact lt_of_not_ge fun le => (Nat.not_succ_le_self _) ((Nat.le_log2 nz).mpr le)
      rw [pwlDrop, if_pos rfl]
      exact (pwl_first (by decide : 2 ≤ 11) (List.pairwise_cons.mp sorted).1 accept
        (room.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)))).symm
    rw [pwlDrop, if_neg eq]

theorem pwl_all {test : ℕ → ℕ → Bool}
    (accept : ∀ i x, 11 ∣ x → test i x = true) (lo top c : ℕ) (J : List ℕ) :
    oxsAll test lo top c (pwlDrop (oxsPrimes J)) = oxsAll test lo top c (oxsPrimes J) := by
  unfold oxsAll
  congr 1
  funext a
  exact congrArg (fun v => top.blt (2^(a+1)) || v)
    (pwl_drop (oxs_sorted J) (accept (a+1)) lo top (a+1))

def pwlTest (go : OrrSearch) (j u v : ℕ) (J : List ℕ) (i x : ℕ) : Bool :=
  Bool.not (paeFilter true x) || Bool.not (pnxFermat (x-1)) ||
    orrChild go j u v J (x-1) i

def pwlVisit (go : OrrSearch) (j u v : ℕ) (J : List ℕ) : OrrVisit :=
  fun lo top c => oxsAll (pwlTest go j u v J) lo top c (pwlDrop (oxsPrimes J))

/-- Multiples of 11 never reach the primality or continuation tests
on the low branch. Equality holds for every callback and interval. -/
theorem pwl_visit (go : OrrSearch) (j u v : ℕ) (J : List ℕ) :
    pwlVisit go j u v J = paeVisit true pnxFermat go j u v J := by
  have accept : ∀ i x, 11 ∣ x → pwlTest go j u v J i x = true := by
    intro i x hit
    simp [pwlTest, paeFilter, Nat.mod_eq_zero_of_dvd hit]
  funext lo top c
  exact pwl_all accept lo top c J

#print axioms pwl_drop
#print axioms pwl_all
#print axioms pwl_visit

end FiveSeedForest
