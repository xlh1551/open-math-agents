import CitrusProduct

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
theorem clk_exchange (n : ℕ) (S : Finset ℕ) :
    (∏ s ∈ S, ∏ q ∈ ctrGroup n S s, clkA q) =
      ∏ q ∈ cedPaid n S, ∏ _s ∈ S.filter (fun s => s ∣ q+1), clkA q := by
  simp only [ctrGroup, prod_filter]
  rw [prod_comm]

theorem clk_repeat (D : Data n S) (h : q ∈ cedPaid n S) :
    (∏ _s ∈ S.filter (fun s => s ∣ q+1), clkA q) ≤ clkA q := by
  obtain ⟨s, sm, dv⟩ := (mem_filter.mp h).2
  have many : 1 ≤ (S.filter (fun t => t ∣ q+1)).card :=
    card_pos.mpr ⟨s, mem_filter.mpr ⟨sm, dv⟩⟩
  rw [prod_const]
  simpa only [pow_one] using pow_le_pow_of_le_one (clk_nonneg D h) (clk_one q) many

theorem clk_overlap (D : Data n S) :
    (∏ s ∈ S, ∏ q ∈ ctrGroup n S s, clkA q) ≤ ∏ q ∈ cedPaid n S, clkA q := by
  rw [clk_exchange]
  exact prod_le_prod (fun _ h => prod_nonneg fun _ _ => clk_nonneg D h)
    (fun _ h => clk_repeat D h)

theorem clk_paid (D : Data n S) :
    (∏ s ∈ S, clkFactor s (charge (sourceForest n S 2) s)) ≤ ∏ q ∈ cedPaid n S, clkA q :=
  (prod_le_prod (fun _ sm => (clk_pos D sm _).le) (fun _ sm => clk_group D sm)).trans
    (clk_overlap D)

#print axioms clk_exchange
#print axioms clk_repeat
#print axioms clk_overlap
#print axioms clk_paid

end FiveSeedForest
