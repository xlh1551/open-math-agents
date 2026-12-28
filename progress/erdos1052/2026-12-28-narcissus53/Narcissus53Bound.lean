import Narcissus53Reserve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def nrxU (b : Bool) (h : ChvVector) : ℚ := ecpU b (fmtBits h) (chvProduct 53 h)
def nrxSlots (b : Bool) (m : ℕ) : ℕ := m - (if b then 22 else 16)
def nrxPart (p : ℕ) : ℚ := (p:ℚ)/(p+1)
def nrxFar : ℚ := nrxPart (2^28)^11

/-- The small graph spends the exact cost of its selected vertices.
After the eleven large slots, every spare slot may be priced at L. -/
def nrxTests (b : Bool) (h : ChvVector) (L : ℕ) (W : Finset ℕ) : Prop :=
  let d := nrxSlots b (fmtBits h)
  let c := ∑ p ∈ W, branchCost p
  let r := arnRatio W
  c ≤ d ∧ nrxU b h < r ∧
    r * (nrxPart L^(d-c) * nrxFar) ≤ nrxU b h * (1+1/2^500)

variable {n L : ℕ} {S X : Finset ℕ} {b : Bool}

theorem nrx_index (D : Data n S) (shape : S = crlLabels 53) (b : Bool) :
    nrxU b (chvVector (sourceForest n S 2) 53) = kdnU n S b := by
  obtain ⟨prod, bits, _⟩ := mlw_index D shape
  rw [nrxU, bits, prod, kdnU]

theorem nrx_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (sub : X ⊆ kdnOutside n S b)
    (lo : ∀ p ∈ kdnOutside n S b \ X, L ≤ p)
    (many : 10 < ((kdnOutside n S b \ X).filter fun q => 2^28 ≤ q).card) :
    nrxTests b (chvVector (sourceForest n S 2) 53) L X := by
  let c := ∑ p ∈ X, branchCost p
  let j := kdnM n S - (c + (if b then 6 else 0) + 5)
  have budget := kdn_budget D hb sub
  have count : (kdnOutside n S b \ X).card ≤ j := by unfold j c; omega
  obtain ⟨more, floor⟩ := kdn_floor count lo many
  obtain ⟨strict, upper⟩ := kdn_interval D large ha hb sub
  have reserve : (if b then 22 else 16) = (if b then 6 else 0) + 5 + (10+1) := by
    cases b <;> decide
  have size : c ≤ nrxSlots b (kdnM n S) := by
    rw [nrxSlots, reserve]
    unfold j at more
    omega
  have rem : j - (10+1) = nrxSlots b (kdnM n S) - c := by
    rw [nrxSlots, reserve]
    unfold j
    omega
  rw [rem] at floor
  have nn : 0 ≤ arnRatio X := prod_nonneg fun _ _ => by positivity
  unfold nrxTests
  rw [nrx_index D shape, (mlw_index D shape).2.1]
  exact ⟨size, strict, (mul_le_mul_of_nonneg_left floor nn).trans upper⟩

theorem nrx_tests (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) (small : L ≤ 58000) :
    nrxTests b (chvVector (sourceForest n S 2) 53) L (nrxPrefix (kdnOutside n S b) L) :=
  nrx_bound D large shape ha (kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha)
    (filter_subset _ _) (nrx_lower _ _) (nrx_large small (nrx_reserve D large shape cost ha))

#print axioms nrx_index
#print axioms nrx_bound
#print axioms nrx_tests

end FiveSeedForest
