import CentaureaProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ}

-- Count a leaf once for every label dividing its shift. Each such extra
-- factor is at most one, so the resulting product remains a lower bound.
theorem ctr_exchange (n : ℕ) (S : Finset ℕ) :
    (∏ s ∈ S, ∏ q ∈ ctrGroup n S s, cedY q) =
      ∏ q ∈ cedPaid n S, ∏ _s ∈ S.filter (fun s => s ∣ q+1), cedY q := by
  simp only [ctrGroup, prod_filter]
  rw [prod_comm]

theorem ctr_repeat (D : Data n S) (h : q ∈ cedPaid n S) :
    (∏ _s ∈ S.filter (fun s => s ∣ q+1), cedY q) ≤ cedY q := by
  obtain ⟨s, sm, dv⟩ := (mem_filter.mp h).2
  have many : 1 ≤ (S.filter (fun t => t ∣ q+1)).card :=
    card_pos.mpr ⟨s, mem_filter.mpr ⟨sm, dv⟩⟩
  rw [prod_const]
  simpa only [pow_one] using pow_le_pow_of_le_one (ctr_nonneg D h) (ced_one q) many

theorem ctr_overlap (D : Data n S) :
    (∏ s ∈ S, ∏ q ∈ ctrGroup n S s, cedY q) ≤ ∏ q ∈ cedPaid n S, cedY q := by
  rw [ctr_exchange]
  exact prod_le_prod (fun _ h => prod_nonneg fun _ _ => ctr_nonneg D h)
    (fun _ h => ctr_repeat D h)

theorem ctr_paid (D : Data n S) :
    (∏ s ∈ S, ctrFactor s (charge (sourceForest n S 2) s)) ≤ ∏ q ∈ cedPaid n S, cedY q :=
  (prod_le_prod (fun _ sm => (ctr_pos D sm _).le) (fun _ sm => ctr_group D sm)).trans
    (ctr_overlap D)

#print axioms ctr_exchange
#print axioms ctr_repeat
#print axioms ctr_overlap
#print axioms ctr_paid

end FiveSeedForest
