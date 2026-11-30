import FiveBinaryCatalogCoverage
import FiveBinaryCostTable3
import FiveBinaryCostTable2
import FiveBinaryCostLayers
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

theorem six_single_terminals : localCatalog 1 7⊆{7,31,37,43,67,127} := by
  apply leaf_list_one.trans
  decide

theorem single_terminal_witness {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) (cheap : oddCost S (blockForest n S d)≤1) :
    ∃r∈terminals (blockForest n S d),r∈localCatalog 1 7 := by
  obtain ⟨s,sm,h⟩:=all_nontrivial_blocks_paid D ids gt
  have pos : 0<oddCost S (blockForest n S d) := h.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) sm)
  have prem:=single_cost_abundance D ids gt (by omega)
  exact cheap_terminal_witness D ids gt (by decide) (by decide) _ (by norm_num) prem cheap (by norm_num)

theorem double_terminal_witness {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) (cheap : oddCost S (blockForest n S d)≤2) :
    ∃r∈terminals (blockForest n S d),r∈localCatalog 2 9 :=
  cheap_terminal_witness D ids gt (by decide) (by decide) _ (by norm_num)
    (cost_2_abundance D ids gt cheap) cheap (by norm_num)

theorem triple_terminal_witness {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) (cheap : oddCost S (blockForest n S d)≤3) :
    ∃r∈terminals (blockForest n S d),r∈localCatalog 3 11 :=
  cheap_terminal_witness D ids gt (by decide) (by decide) _ (by norm_num)
    (cost_3_abundance D ids gt cheap) cheap (by norm_num)

theorem small_leaf_counts {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    (costLayer n S 1).card≤6 ∧ (costLayer n S 2).card≤13 ∧ (costLayer n S 3).card≤20 := by
  have count (e b cap : ℕ) (size : (localCatalog e b).card≤cap)
      (witness : ∀d∈costLayer n S e,∃r∈terminals (blockForest n S d),r∈localCatalog e b) :
      (costLayer n S e).card≤cap :=
    (count_in_catalog D (fun d m => (layer_spec m).1) witness).trans size
  exact ⟨count 1 7 6 ((card_le_card leaf_list_one).trans (by decide))
    (fun d m => single_terminal_witness D (layer_spec m).1 (layer_spec m).2.1 (layer_spec m).2.2),
    count 2 9 13 ((card_le_card leaf_list_two).trans (by decide))
    (fun d m => double_terminal_witness D (layer_spec m).1 (layer_spec m).2.1 (layer_spec m).2.2),
    count 3 11 20 ((card_le_card leaf_list_three).trans (by decide))
    (fun d m => triple_terminal_witness D (layer_spec m).1 (layer_spec m).2.1 (layer_spec m).2.2)⟩

theorem fourfold_leaf_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    4*((padicValNat 2 n).divisors.card-1)≤39+∑s∈S,n.factorization s := by
  have zero:=layer_zero D
  obtain ⟨one,two,three⟩:=small_leaf_counts D
  have h:=layer_budget (k:=4) D
  norm_num [sum_range_succ] at h
  omega
end FiveSeedForest
#print axioms FiveSeedForest.six_single_terminals
#print axioms FiveSeedForest.single_terminal_witness
#print axioms FiveSeedForest.small_leaf_counts
#print axioms FiveSeedForest.fourfold_leaf_budget
