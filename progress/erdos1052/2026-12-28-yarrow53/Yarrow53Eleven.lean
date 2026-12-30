import Xylosma53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

theorem yrr_prime : Nat.Prime 1691123713 := by
  apply FermatIndexClosure.prime_certificate (a := 7) (fuel := 31)
    (fs := [(2,15),(3,1),(17203,1)]) (by decide) (by decide) ?_
    (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> norm_num1

/-- A new obstruction for the high branch at eleven. This requires
neither the support choice nor a bound on the binary cost. -/
theorem yrr_eleven (D : Data n S) (four : 4 ∣ n.factorization 11) :
    4096 ∣ n.factorization 11 := by
  have first : 11 ∈ crdOutside n S := crd_cover D
    (by rcases D.shape with e|e <;> rw [e] <;> decide)
  apply cne_lift (cne_extra D four) (by decide +kernel : 1691123713 ∣ 11^2048+1)
  intro hit
  obtain ⟨pm, eq⟩ := cne_jump D first yrr_prime (by decide) hit
  exact cne_avoid D pm (v := 23) (by decide) (by decide) (by rw [eq]; decide)

#print axioms yrr_prime
#print axioms yrr_eleven

end FiveSeedForest
