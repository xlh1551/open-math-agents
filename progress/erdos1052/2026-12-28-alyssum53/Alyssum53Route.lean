import Alisma53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

/-- Split ordinary catalogue states by their unreduced numerator.
At the remaining states, pieces can split on the first minimum and
then, for one chosen first minimum, on the second. -/
def alyGate (busy : ℕ → ℕ → Bool) (a : ℕ → ℕ) (s x h : ℕ) : Bool :=
  !busy x h && a x == s

def alyFirst (f special : ℕ) (b : ℕ → ℕ) (s _x _h d p : ℕ) : Bool :=
  (d != f+1) || (p != special && b p == s)

def alySecond (f special : ℕ) (c : ℕ → ℕ) (s _x _h d p : ℕ) : Bool :=
  (d != f+1 || p == special) && (d != f || c p == s)

variable {B C : List ℕ} {T U : ℕ → ℕ} {n f k : ℕ} {S : Finset ℕ}

theorem aly_first (x h f special : ℕ) (b path : ℕ → ℕ) (other : path (f+1) ≠ special) :
    ∀ d < f+2, alyFirst f special b (b (path (f+1))) x h d (path d) = true := by
  intro d _
  by_cases eq : d = f+1
  · simp [alyFirst, eq, other]
  simp [alyFirst, eq]

theorem aly_second (x h f special : ℕ) (c path : ℕ → ℕ) (eq : path (f+1) = special) :
    ∀ d < f+2, alySecond f special c (c (path f)) x h d (path d) = true := by
  intro d _
  by_cases first : d = f+1
  · simp [alySecond, first, eq]
  by_cases second : d = f
  · simp [alySecond, second]
  simp [alySecond, first, second]

/-- Any three bucket functions work. Only the buckets in their ranges
must be checked. With f+2 ordered steps the first two indices are f+1
and f, independently of the branch. -/
theorem aly_route (cert35 : aliCertified B T 35) (cert44 : aliCertified C U 44)
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (busy : ℕ → ℕ → Bool) (special : ℕ) (a b c : ℕ → ℕ)
    (plain : ∀ x, aliPart B C T U k (f+2) (alyGate busy a (a x))
      (fun _ _ _ _ => true) = true)
    (first : ∀ p, aliPart B C T U k (f+2) busy (alyFirst f special b (b p)) = true)
    (second : ∀ q, aliPart B C T U k (f+2) busy (alySecond f special c (c q)) = true) :
    (adoRoots n S).card ≤ k := by
  apply ali_bound (f := f+2) cert35 cert44 D large cost at60
  intro x h path
  cases active : busy x h with
  | false =>
    exact ⟨alyGate busy a (a x), fun _ _ _ _ => true,
      by simp [alyGate, active], fun _ _ => rfl, plain x⟩
  | true =>
    by_cases eq : path (f+1) = special
    · exact ⟨busy, alySecond f special c (c (path f)), active,
        aly_second x h f special c path eq, second (path f)⟩
    exact ⟨busy, alyFirst f special b (b (path (f+1))), active,
      aly_first x h f special b path eq, first (path (f+1))⟩

#print axioms aly_first
#print axioms aly_second
#print axioms aly_route

end FiveSeedForest
