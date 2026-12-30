import Yellowwood53First

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

theorem yyw_period26 (k : ℕ) (hit : 10383361 ∣ 17^(512*k)+1) :
    ∃ u : ℕ, Odd u ∧ 512*k = 512*26*u := by
  refine yyw_period (d := 13) (b := 3924572) (q := 10383361) ?_ ?_ ?_ ?_ ?_ hit
  · exact ⟨6, rfl⟩
  · decide +kernel
  · decide +kernel
  · decide
  decide +kernel

theorem yyw_prime : Nat.Prime 1198081 := by
  apply FermatIndexClosure.prime_certificate (a := 14) (fuel := 21)
    (fs := [(2,11),(3,2),(5,1),(13,1)]) (by decide) (by decide) ?_
    (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> norm_num1

/-- The second obstruction occurs one step later. -/
theorem yyw_second (D : Data n S) (large : 17 ≤ padicValNat 2 n) (sm : 17 ∈ S) :
    ¬10383361 ∣ crdPower n 17+1 := by
  intro hit
  have level := deu_lift D large (mem_erase.mpr ⟨by decide, sm⟩)
  have bad := yyw_transfer level yyw_period26
    (by decide +kernel : 1198081 ∣ 17^(512*26)+1) hit
  obtain ⟨pm, eq⟩ := cne_jump D (crd_cover D sm) yyw_prime (by decide) bad
  exact cne_avoid D pm (v := 353) (by decide) (by decide) (by rw [eq]; decide)

#print axioms yyw_period26
#print axioms yyw_prime
#print axioms yyw_second

end FiveSeedForest
