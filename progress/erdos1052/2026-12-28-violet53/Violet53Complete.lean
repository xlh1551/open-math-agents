import Violet53Factor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n m : ℕ} {S W A : Finset ℕ}

/-- Remove the least vertex from a residual search. It is an allowed
prime, and its shift is a positive power of two times the product
of a subset of the available primes. -/
theorem vlt_complete (D : Data n S) (ready : vltReady n S W A)
    (mm : m ∈ W) (least : ∀ q ∈ W, m ≤ q) :
    m.Prime ∧ m % 6 = 1 ∧ m ∉ tulKeys false ∧ vltSpent m ⊆ A ∧
    (∃ i : ℕ, 0 < i ∧ m+1 = 2^i * ∏ p ∈ vltSpent m, p) ∧
    vltReady n S (W.erase m) (insert m (A \ vltSpent m)) ∧
    (∀ q ∈ W.erase m, m+1 ≤ q) ∧
    (m:ℚ)/(m+1) * arnRatio (W.erase m) = arnRatio W := by
  obtain ⟨sub, dis, room⟩ := ready
  obtain ⟨pr, rem⟩ := ced_spec D (sub mm)
  have odd := Nat.odd_iff.mpr (by omega : m%2 = 1)
  have inc := erase_subset m W
  refine ⟨pr, rem, disjoint_left.mp dis mm, vlt_subset room mm least odd pr.one_lt,
    vlt_factor room mm odd, ⟨inc.trans sub, disjoint_left.mpr ?_, vlt_move room mm⟩, ?_, ?_⟩
  · intro q qm
    exact disjoint_left.mp dis (inc qm)
  · intro q qm
    obtain ⟨ne, hit⟩ := mem_erase.mp qm
    have le := least q hit
    omega
  exact mul_prod_erase W (fun q : ℕ => (q:ℚ)/(q+1)) mm

#print axioms vlt_complete

end FiveSeedForest
