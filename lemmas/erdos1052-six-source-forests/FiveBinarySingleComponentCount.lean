import FiveBinaryThreeSingleTerminals
import FiveBinarySourceExclusion
namespace FiveSeedForest
open FiveNoFive FermatSquarefree Finset
set_option maxHeartbeats 2000000

theorem single_component_count {n : ℕ} {S U : Finset ℕ} (D : Data n S)
    (w : ∀d∈costLayer n S 1,∃r∈blockForest n S d,r∈U) : (costLayer n S 1).card≤U.card := by
  classical
  let J:=costLayer n S 1
  let f (d : ℕ):=if m:d∈J then (w d m).choose else 0
  have sp (d : ℕ) (m : d∈J) : f d∈blockForest n S d ∧ f d∈U := by
    simpa only [f,dif_pos m] using (w d m).choose_spec
  have inj : Set.InjOn f ↑J := by
    intro d dm t tm eq
    by_contra ne
    exact disjoint_left.mp (block_forests_disjoint D (layer_spec dm).1 (layer_spec tm).1 ne) (sp d dm).1 (eq ▸ (sp t tm).1)
  change J.card≤U.card
  rw [←card_image_of_injOn inj]
  exact card_le_card (fun r m => by obtain ⟨d,dm,rfl⟩:=mem_image.mp m;exact (sp d dm).2)

theorem at_most_three_single {n : ℕ} {S : Finset ℕ} (D : Data n S) : (costLayer n S 1).card≤3 := by
  apply (single_component_count (U:={7,31,43}) D _).trans (by decide)
  intro d m
  obtain ⟨ids,gt,cheap⟩:=layer_spec m
  obtain ⟨r,leaf,h⟩:=three_single_terminals D ids gt cheap
  exact ⟨r,(mem_filter.mp leaf).1,h⟩

theorem at_most_two_single {n : ℕ} {S : Finset ℕ} (D : Data n S) (res : n.factorization 11%4=2) :
    (costLayer n S 1).card≤2 := by
  classical
  apply (single_component_count (U:={7,43}) D _).trans (by decide)
  intro d m
  obtain ⟨ids,gt,cheap⟩:=layer_spec m
  obtain ⟨r,leaf,h⟩:=three_single_terminals D ids gt cheap
  have rm:=(mem_filter.mp leaf).1
  refine ⟨r,rm,?_⟩
  have no:= (binary_excludes_31 D ((block_dvd (by omega : 0<d)).trans (binary_lift D ids)) res).2
  have ne : r≠31:=fun e => no (e ▸ rm)
  simp only [mem_insert,mem_singleton] at h ⊢
  tauto

theorem single_sevenfold_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    7*((padicValNat 2 n).divisors.card-1)≤183+∑s∈S,n.factorization s := by
  have zero:=layer_zero D
  have one:=at_most_three_single D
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
  omega
end FiveSeedForest
#print axioms FiveSeedForest.at_most_three_single
#print axioms FiveSeedForest.at_most_two_single
#print axioms FiveSeedForest.single_sevenfold_budget
