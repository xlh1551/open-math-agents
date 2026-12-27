import CornflowerProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ}

-- A paid terminal with several labels may be counted in each group.
-- Its extra factors are all positive and at most one.
theorem cfz_exchange (n : ℕ) (S : Finset ℕ) :
    (∏ s ∈ S, ∏ q ∈ ctrGroup n S s, cfzA q) =
      ∏ q ∈ cedPaid n S, ∏ _s ∈ S.filter (fun s => s ∣ q+1), cfzA q := by
  simp only [ctrGroup, prod_filter]
  rw [prod_comm]

theorem cfz_repeat (D : Data n S) (h : q ∈ cedPaid n S) :
    (∏ _s ∈ S.filter (fun s => s ∣ q+1), cfzA q) ≤ cfzA q := by
  obtain ⟨s, sm, dv⟩ := (mem_filter.mp h).2
  have many : 1 ≤ (S.filter (fun t => t ∣ q+1)).card :=
    card_pos.mpr ⟨s, mem_filter.mpr ⟨sm, dv⟩⟩
  rw [prod_const]
  simpa only [pow_one] using pow_le_pow_of_le_one (cfz_nonneg D h) (cfz_one q) many

theorem cfz_overlap (D : Data n S) :
    (∏ s ∈ S, ∏ q ∈ ctrGroup n S s, cfzA q) ≤ ∏ q ∈ cedPaid n S, cfzA q := by
  rw [cfz_exchange]
  exact prod_le_prod (fun _ h => prod_nonneg fun _ _ => cfz_nonneg D h)
    (fun _ h => cfz_repeat D h)

theorem cfz_paid (D : Data n S) :
    (∏ s ∈ S, cfzFactor s (charge (sourceForest n S 2) s)) ≤ ∏ q ∈ cedPaid n S, cfzA q :=
  (prod_le_prod (fun _ sm => (cfz_pos D sm _).le) (fun _ sm => cfz_group D sm)).trans
    (cfz_overlap D)

#print axioms cfz_exchange
#print axioms cfz_repeat
#print axioms cfz_overlap
#print axioms cfz_paid

end FiveSeedForest
