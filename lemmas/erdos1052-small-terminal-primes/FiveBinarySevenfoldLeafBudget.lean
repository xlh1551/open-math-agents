import FiveBinarySmallLeafCatalog
import FiveBinaryCostTable4
import FiveBinaryCostTable6
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxHeartbeats 2500000

theorem four_terminal_witness {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) (cheap : oddCost S (blockForest n S d)≤4) :
    ∃r∈terminals (blockForest n S d),r∈localCatalog 4 15 :=
  cheap_terminal_witness D ids gt (by decide) (by decide) _ (by norm_num)
    (cost_4_abundance D ids gt cheap) cheap (by norm_num)

theorem six_terminal_witness {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) (cheap : oddCost S (blockForest n S d)≤6) :
    ∃r∈terminals (blockForest n S d),r∈localCatalog 6 15 :=
  cheap_terminal_witness D ids gt (by decide) (by decide) _ (by norm_num)
    (cost_6_abundance D ids gt cheap) cheap (by norm_num)

theorem forty_nine_six {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    (costLayer n S 6).card≤49 := by
  have h:=count_in_catalog (J:=costLayer n S 6) D (fun d m => (layer_spec m).1)
    (fun d m => six_terminal_witness D (layer_spec m).1 (layer_spec m).2.1 (layer_spec m).2.2)
  exact h.trans ((card_le_card leaf_list_six).trans (by decide))

theorem sevenfold_leaf_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    7*((padicValNat 2 n).divisors.card-1)≤186+∑s∈S,n.factorization s := by
  have zero:=layer_zero D
  obtain ⟨one,two,three⟩:=small_leaf_counts D
  have six:=forty_nine_six D
  have capped (i : ℕ) (ord : i≤6) : (costLayer n S i).card≤49 := by
    apply le_trans _ six
    apply card_le_card
    intro d dm
    obtain ⟨mem,h⟩:=mem_filter.mp dm
    exact mem_filter.mpr ⟨mem,h.trans ord⟩
  have four:=capped 4 (by decide)
  have five:=capped 5 (by decide)
  have h:=layer_budget (k:=7) D
  norm_num [sum_range_succ] at h
  omega
end FiveSeedForest
#print axioms FiveSeedForest.six_terminal_witness
#print axioms FiveSeedForest.forty_nine_six
#print axioms FiveSeedForest.sevenfold_leaf_budget
