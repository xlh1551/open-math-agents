import EremurusData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open ErmMode

variable {n : ℕ} {S W : Finset ℕ}

theorem erm_cover_test (m : ErmMode) : ∀ x ∈ ermVerts m,
    x ∈ ermFixed m ∨ x ∈ ermKeys m ∨ x ∈ (ermVerts m).image (ermParent m) := by
  cases m <;> decide +kernel

theorem erm_cap_test (m : ErmMode) : ∀ x ∈ ermVerts m,
    ermWgt m x ≤ ermL m ∧ ermWgt m x + ermPen m (ermParent m x) ≤ ermPen m x := by
  cases m <;> decide +kernel

theorem erm_key_test (m : ErmMode) : ∀ x ∈ ermKeys m,
    1 < x ∧ (1+ermPen m x)*ctiY false x ≤ 1 := by
  cases m <;> decide +kernel

theorem erm_edge_test (m : ErmMode) : ∀ q ∈ ermVerts m, ermPen m (ermParent m q) ≠ 0 →
    2 ≤ ermAlt m q ∧
    (1+ermPen m (ermParent m q))*((q:ℚ)-ctiC false q) ≤ (q:ℚ)-2/(ermAlt m q:ℚ) := by
  cases m <;> decide +kernel

/-- A proper divisor witnesses every admissible smaller alternative. -/
theorem erm_short (m : ErmMode) : ∀ q ∈ ermVerts m, ∀ k ∈ List.range (ermAlt m q),
    k%6 = 2 → ¬5 ∣ k → (k = 14 → q ≤ 7) → (k = 26 → q ≤ 13) →
      q*k-1 = ermParent m q ∨ ∃ d ∈ ermDivs, 1 < d ∧ d < q*k-1 ∧ d ∣ q*k-1 := by
  cases m <;> decide +kernel

theorem erm_limit (m : ErmMode) (D : Data n S) (C : chrClosed n S W)
    {q r k : ℕ} (qv : q ∈ ermVerts m) (qm : q ∈ W) (miss : ermParent m q ∉ W)
    (rm : r ∈ W) (eq : r+1 = q*k) (least : ∀ x ∈ W, x ∣ r+1 → q ≤ x) :
    ermAlt m q ≤ k := by
  by_contra small
  obtain ⟨rem, five, low, mid, _⟩ := chr_multiplier D C rm qm eq least
  have same : q*k-1 = r := by omega
  have step := erm_short m q qv k (List.mem_range.mpr (lt_of_not_ge small)) rem five low mid
  rw [same] at step
  rcases step with hit | ⟨d, _, lo, hi, dv⟩
  · exact miss (hit ▸ rm)
  exact Nat.not_prime_of_dvd_of_lt dv lo hi (ced_spec D (C.1 rm)).1

theorem erm_num (m : ErmMode) :
    1 < ermD m * (1 + (∑ x ∈ ermVerts m, ermWgt m x) - ((ermNeed m - 1 : ℕ):ℚ)*ermL m) := by
  have nd : ((ermData m).map Prod.fst).Nodup := by cases m <;> decide +kernel
  rw [ermVerts, List.sum_toFinset _ nd]
  cases m <;> decide +kernel

theorem erm_baseline (m : ErmMode) :
    ermD m * elcU (ermLow m) ≤
      cinPair (ermPair m) * ((∏ x ∈ ermPool m, ctiY false x) * (1-2*ermR m)) := by
  have nd : (ermUse m).Nodup := by cases m <;> decide +kernel
  rw [ermPool, List.prod_toFinset _ nd]
  cases m <;> decide +kernel

#print axioms erm_cover_test
#print axioms erm_cap_test
#print axioms erm_key_test
#print axioms erm_edge_test
#print axioms erm_short
#print axioms erm_limit
#print axioms erm_num
#print axioms erm_baseline

end FiveSeedForest
