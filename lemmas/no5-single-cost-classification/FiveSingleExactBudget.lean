import FiveSingleCostClassification
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxHeartbeats 1500000

theorem binary_cost_lower {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    2*((padicValNat 2 n).divisors.card-1) ≤
      (∑d∈properIndices (padicValNat 2 n),oddCost S (blockForest n S d))+
      (if 7∣padicValNat 2 n then 1 else 0) := by
  let a:=padicValNat 2 n
  have pos:=D.residue
  have v:=count_layers (properIndices a) (fun d => oddCost S (blockForest n S d)) 2
  change 2*(properIndices a).card ≤ _ + ∑i∈range 2,(costLayer n S i).card at v
  rw [proper_card (by dsimp [a];omega)] at v
  norm_num only [sum_range_succ,sum_range_zero,zero_add,layer_zero D] at v
  rw [single_layer_exact D big h13] at v
  split_ifs at v ⊢ <;> simpa using v

theorem target_sevenfold_budget {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    7*((padicValNat 2 n).divisors.card-1) ≤
      180+(if 7∣padicValNat 2 n then 1 else 0)+∑s∈S,n.factorization s := by
  have zero:=layer_zero D
  have one:=single_layer_exact D big h13
  obtain ⟨_,two,three⟩:=small_leaf_counts D
  have six:=forty_nine_six D
  have capped (i : ℕ) (ord : i≤6) : (costLayer n S i).card≤49 := by
    apply le_trans _ six
    apply card_le_card
    intro d dm
    obtain ⟨mem,h⟩:=mem_filter.mp dm
    exact mem_filter.mpr ⟨mem,h.trans ord⟩
  have four:=capped 4 (by decide)
  have five:=capped 5 (by decide)
  have budget:=layer_budget (k:=7) D
  norm_num [sum_range_succ] at budget
  rw [one] at budget
  split_ifs at budget ⊢ <;> simp only [card_empty,card_singleton] at budget <;> omega
end FiveSeedForest
#print axioms FiveSeedForest.binary_cost_lower
#print axioms FiveSeedForest.target_sevenfold_budget
