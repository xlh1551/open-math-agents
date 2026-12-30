import Alyssum53Route

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

/-- These constants distribute work only. The partition theorem does
not assume that any of these three catalogue states is reachable. -/
def alyBusy (x h : ℕ) : Bool :=
  (h == 22 && (x == 78295126882229324171621603961650333799562088087141940861319477 ||
    x == 67997805902350664923676355711700566224744465618096490167962597)) ||
  (h == 21 && x == 2378914408226694799693763792056183264049041875160298607714553962469)

def alyPlain (B C : List ℕ) (T U : ℕ → ℕ) (s : ℕ) : Bool :=
  aliPart B C T U 18 6 (alyGate alyBusy (fun x => x/807%4) s) (fun _ _ _ _ => true)

def alyMajor (B C : List ℕ) (T U : ℕ → ℕ) (s : ℕ) : Bool :=
  aliPart B C T U 18 6 alyBusy (alyFirst 4 2166721 (fun p => p/2225%8) s)

def alyMinor (B C : List ℕ) (T U : ℕ → ℕ) (s : ℕ) : Bool :=
  aliPart B C T U 18 6 alyBusy (alySecond 4 2166721 (fun q => q/1243%3) s)

/-- The finite computation left after obtaining both coverage proofs. -/
def alyChecks (B C : List ℕ) (T U : ℕ → ℕ) : Prop :=
  (∀ s < 4, alyPlain B C T U s = true) ∧
  (∀ s < 8, alyMajor B C T U s = true) ∧
  (∀ s < 3, alyMinor B C T U s = true)

variable {B C : List ℕ} {T U : ℕ → ℕ} {n : ℕ} {S : Finset ℕ}

/-- Conditional reduction to fifteen pieces with reserve nineteen
and six ordered steps. The table and search hypotheses are explicit. -/
theorem aly_roots (cert35 : aliCertified B T 35) (cert44 : aliCertified C U 44)
    (checks : alyChecks B C T U)
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ((crdOutside n S \ S).filter (yrrRoot n S)).card ≤ 18 := by
  apply aly_route (k := 18) (f := 4) cert35 cert44 D large cost at60 alyBusy 2166721
    (fun x => x/807%4) (fun p => p/2225%8) (fun q => q/1243%3)
  · exact fun x => checks.1 (x/807%4) (Nat.mod_lt _ (by decide))
  · exact fun p => checks.2.1 (p/2225%8) (Nat.mod_lt _ (by decide))
  exact fun q => checks.2.2 (q/1243%3) (Nat.mod_lt _ (by decide))

theorem aly_complete (cert35 : aliCertified B T 35) (cert44 : aliCertified C U 44)
    (checks : alyChecks B C T U)
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 18 :=
  (acn_divisors D large (scl_equality D large cost).1).trans
    (aly_roots cert35 cert44 checks D large cost at60)

theorem aly_raise (cert35 : aliCertified B T 35) (cert44 : aliCertified C U 44)
    (checks : alyChecks B C T U)
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 18 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 =>
    many.not_ge (aly_complete cert35 cert44 checks D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms aly_roots
#print axioms aly_complete
#print axioms aly_raise

end FiveSeedForest
