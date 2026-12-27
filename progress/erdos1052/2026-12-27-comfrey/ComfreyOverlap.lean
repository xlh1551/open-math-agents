import ComfreyProduct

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
theorem cmz_exchange (n : ℕ) (S : Finset ℕ) :
    (∏ s ∈ S, ∏ q ∈ ctrGroup n S s, cmzA q) =
      ∏ q ∈ cedPaid n S, ∏ _s ∈ S.filter (fun s => s ∣ q+1), cmzA q := by
  simp only [ctrGroup, prod_filter]
  rw [prod_comm]

theorem cmz_repeat (D : Data n S) (h : q ∈ cedPaid n S) :
    (∏ _s ∈ S.filter (fun s => s ∣ q+1), cmzA q) ≤ cmzA q := by
  obtain ⟨s, sm, dv⟩ := (mem_filter.mp h).2
  have many : 1 ≤ (S.filter (fun t => t ∣ q+1)).card :=
    card_pos.mpr ⟨s, mem_filter.mpr ⟨sm, dv⟩⟩
  rw [prod_const]
  simpa only [pow_one] using pow_le_pow_of_le_one (cmz_nonneg D h) (cmz_one q) many

theorem cmz_overlap (D : Data n S) :
    (∏ s ∈ S, ∏ q ∈ ctrGroup n S s, cmzA q) ≤ ∏ q ∈ cedPaid n S, cmzA q := by
  rw [cmz_exchange]
  exact prod_le_prod (fun _ h => prod_nonneg fun _ _ => cmz_nonneg D h)
    (fun _ h => cmz_repeat D h)

theorem cmz_paid (D : Data n S) :
    (∏ s ∈ S, cmzFactor s (charge (sourceForest n S 2) s)) ≤ ∏ q ∈ cedPaid n S, cmzA q :=
  (prod_le_prod (fun _ sm => (cmz_pos D sm _).le) (fun _ sm => cmz_group D sm)).trans
    (cmz_overlap D)

#print axioms cmz_exchange
#print axioms cmz_repeat
#print axioms cmz_overlap
#print axioms cmz_paid

end FiveSeedForest
