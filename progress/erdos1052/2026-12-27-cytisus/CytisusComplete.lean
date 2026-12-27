import CytisusChecks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

/-- Under cost eleven the two exponent flags coincide. -/
theorem cyt_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    S = crlLabels 53 ∧ (b = true ↔ n.factorization 11 = 2) := by
  obtain ⟨shape, cases11⟩ := cymb_eleven D large cost
  refine ⟨shape, fun on => cases11.resolve_right (hb.mp on), fun eq => hb.mpr ?_⟩
  rw [eq]
  decide

/-- The selected key set is the intersection of the actual paid keys with
the full tested prefix, irrespective of the other untested primes. -/
theorem cyt_table (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let v := chvVector (sourceForest n S 2) 53
    ∃ L, cypdRoots n S b L ∧
      (v, ctoFree n S b L ∩ {7,31,127}, cypKeys n S b ∩ cytFlags b) ∈ cytRows b := by
  intro v
  obtain ⟨shape, ha⟩ := cyt_cases D large cost hb
  have size : oddCost (crlLabels 53) (sourceForest n S 2) = 11 := by
    rw [← shape]
    exact cost
  have mem : v ∈ cmvVectors 11 := (cfv_expand (t := 53) (Or.inr rfl) _ size).1
  obtain ⟨ini, L, roots, C, eq, sub, no31, out, test⟩ := cyn_tests D large ha hb rfl (Or.inr rfl) shape
  subst C
  exact ⟨L, roots, cyt_sound (cyt_check b v mem) ini sub no31 out test⟩

theorem cyt_constraints (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) :
    let T := sourceForest n S 2
    1 ≤ charge T 17 ∧ 1 ≤ charge T 79 ∧ charge T 11 ≤ 3 := by
  intro T
  let b := decide (¬4 ∣ n.factorization 11)
  have hb : b = true ↔ ¬4 ∣ n.factorization 11 := decide_eq_true_iff
  obtain ⟨L, _, hit⟩ := cyt_table D large cost hb
  have allRows (a : Bool) : ∀ x ∈ cytRows a,
      1 ≤ x.1.2.1 ∧ 1 ≤ x.1.2.2.2.2 ∧ x.1.1 ≤ 3 := by
    cases a <;> decide +kernel
  exact allRows b _ hit

theorem cyt_window (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n + 1 - charge T 2
    49 ≤ m ∧ m ≤ 62 := by
  intro T m
  let b := decide (¬4 ∣ n.factorization 11)
  have hb : b = true ↔ ¬4 ∣ n.factorization 11 := decide_eq_true_iff
  obtain ⟨L, _, hit⟩ := cyt_table D large cost hb
  have sharp (a : Bool) : ∀ x ∈ cytRows a, 49 ≤ Nat.log2 (chvProduct 53 x.1) + 1 := by
    cases a <;> decide +kernel
  have bound := And.intro (sharp b _ hit) (cyt_range b _ hit).2
  have shape := (cyt_cases D large cost hb).1
  have size : oddCost (crlLabels 53) T = 11 := by rw [← shape]; exact cost
  have prod := (cfv_expand (t := 53) (Or.inr rfl) T size).2.1
  rw [← shape] at prod
  have idx : m = Nat.log2 (aubOdd S T) + 1 := chv_index D
  rw [idx, ← prod]
  exact bound

theorem cyt_extra (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) {L : Finset ℕ}
    (roots : cypdRoots n S b L) : ∃ q ∈ csmW n S b L, 58000 ≤ q :=
  cyn_extra D large (cyt_cases D large cost hb).2 hb roots (cyt_window D large cost).2

#print axioms cyt_cases
#print axioms cyt_table
#print axioms cyt_constraints
#print axioms cyt_window
#print axioms cyt_extra

end FiveSeedForest
