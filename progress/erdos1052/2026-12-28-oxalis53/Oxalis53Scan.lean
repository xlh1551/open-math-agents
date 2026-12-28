import Osmanthus53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {q w z x top : ℕ} {V : List ℕ}

/-- Entries from the repeated support stay on the list after use.
An ordinary entry is available only once. -/
def oxsRepeat (q : ℕ) : Bool :=
  q == 11 || q == 17 || q == 19 || q == 53 || q == 79

def oxsRest (q : ℕ) (V : List ℕ) := if oxsRepeat q then q::V else V

def oxsCover (w : ℕ) (V : List ℕ) : Prop :=
  ∀ s : ℕ, s.Prime → s ∣ w → s ∈ V ∧ (s^2 ∣ w → oxsRepeat s = true)

theorem oxs_take (cover : oxsCover w (q::V)) (eq : w = q*z) :
    oxsCover z (oxsRest q V) := by
  have dv : z ∣ w := by rw [eq]; exact dvd_mul_left _ _
  intro s pr hit
  obtain ⟨inside, rep⟩ := cover s pr (hit.trans dv)
  refine ⟨?_, fun sq => rep (sq.trans dv)⟩
  unfold oxsRest
  split
  · exact inside
  rename_i single
  rcases List.mem_cons.mp inside with e | m
  · subst s
    exact (single (rep (by rw [eq,pow_two]; exact mul_dvd_mul_left q hit))).elim
  exact m

/-- Generate one more odd factor in nondecreasing order. The suffix is
sorted, so a single comparison can discard all of its remaining entries. -/
def oxsScan (next : ℕ → List ℕ → Bool) (x top : ℕ) : List ℕ → Bool
  | [] => true
  | q::V => top.blt (x*q) ||
      (next (x*q) (oxsRest q V) && oxsScan next x top V)

theorem oxs_scan {next : ℕ → List ℕ → Bool}
    (sorted : V.Pairwise (· ≤ ·)) (cover : oxsCover w V)
    (wp : 0 < w) (ne : w ≠ 1) (le : x*w ≤ top)
    (test : oxsScan next x top V = true) :
    ∃ q z W, 2 ≤ q ∧ w = q*z ∧ W.Pairwise (· ≤ ·) ∧ oxsCover z W ∧
      next (x*q) W = true := by
  obtain ⟨s,pr,dv⟩ := Nat.exists_prime_and_dvd ne
  induction V with
  | nil => exact (List.not_mem_nil (cover s pr dv).1).elim
  | cons q V ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    have small : q ≤ s := by
      rcases List.mem_cons.mp (cover s pr dv).1 with eq|m
      · exact eq.ge
      exact first s m
    have bound := (Nat.mul_le_mul_left x (small.trans (Nat.le_of_dvd wp dv))).trans le
    rw [oxsScan, ger_blt bound, Bool.false_or, Bool.and_eq_true] at test
    by_cases take : q.Prime ∧ q ∣ w
    · obtain ⟨z, eq⟩ := take.2
      refine ⟨q,z,oxsRest q V,take.1.two_le,eq,?_,oxs_take cover eq,test.1⟩
      unfold oxsRest
      split
      · exact sorted
      exact tail
    refine ih tail ?_ test.2
    intro t tp td
    obtain ⟨m,rep⟩ := cover t tp td
    exact ⟨(List.mem_cons.mp m).resolve_left (fun e => take (e ▸ And.intro tp td)),rep⟩

#print axioms oxs_take
#print axioms oxs_scan

end FiveSeedForest
