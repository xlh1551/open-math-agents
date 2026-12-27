import CannaStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n b E d : ℕ} {S : Finset ℕ}

theorem cnn_subset (D : Data n S) (seed : ArnSeed n S (b*E))
    {H : Finset ℕ} (sub : H ⊆ E.divisors.erase 1) :
    (∏ i ∈ H, cngBlock b E i) ∣ arnU (b*E) := by
  have sq := aph_squarefree D seed.base seed.odd.pos
  exact (prod_dvd_prod_of_subset _ _ (cngBlock b E) sub).trans (cng_dvd seed.odd sq)

theorem cnn_sum (D : Data n S) (seed : ArnSeed n S (b*E))
    (hi : cltCut d ≤ b) (H : Finset ℕ) (sub : H ⊆ E.divisors.erase 1) :
    let T := forest (ordinary n S) (∏ i ∈ H, cngBlock b E i)
    H.card ≤ oddCost S T ∧ d*H.card ≤ oddCost S T + d*clnScore d S T := by
  induction H using Finset.induction_on with
  | empty =>
    rw [card_empty, mul_zero]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | @insert i H out ih =>
    obtain ⟨h1,h2⟩ := ih (fun _ m => sub (mem_insert_of_mem m))
    have div := Nat.dvd_of_mem_divisors (mem_erase.mp (sub (mem_insert_self i H))).2
    have cap := cnn_subset D seed sub
    rw [prod_insert out] at cap
    obtain ⟨s1,s2⟩ := cnn_step D seed hi div cap
    rw [card_insert_of_notMem out, prod_insert out, Nat.mul_succ]
    exact ⟨(Nat.add_le_add_right h1 1).trans s1, (Nat.add_le_add_right h2 d).trans s2⟩

#print axioms cnn_subset
#print axioms cnn_sum

end FiveSeedForest
