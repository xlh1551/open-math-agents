import ZephyrGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def zephyrGaps (Z : ℕ) : Finset ℕ := by
  classical
  exact (Icc 3 Z).filter Odd

noncomputable def zephyrSmall (N Z : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun e => ∃ g≤Z, ZephyrWitness e g

theorem zephyr_cover (N M Z : ℕ) :
    (zephyrSmall N Z).card ≤ M + ∑ g∈zephyrGaps Z,(zephyrExponents N M g).card := by
  have sub : zephyrSmall N Z ⊆ Icc 1 M ∪ (zephyrGaps Z).biUnion (zephyrExponents N M) := by
    intro e he
    obtain ⟨range,g,cap,hit⟩ := mem_filter.mp he
    obtain ⟨ep,le⟩ := mem_Icc.mp range
    rcases le_or_gt e M with low|hi
    · exact mem_union_left _ (mem_Icc.mpr ⟨ep,low⟩)
    obtain ⟨gp,odd⟩ := zephyr_witness_gap hit
    exact mem_union_right _ (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_Icc.mpr ⟨gp,cap⟩,odd⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,le⟩,hit⟩⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (by rw [Nat.card_Icc];omega) card_biUnion_le

open FiveNoFive FiveSuccessorCatalog

theorem zephyr_inclusion {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (le : padicValNat 2 n≤N) (small : padicValNat 2 n+4-4*bayHeight d≤Z) :
    padicValNat 2 n∈zephyrSmall N Z := by
  have res := D.residue
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le⟩,_,small,zephyr_data D free⟩

#print axioms zephyr_cover
#print axioms zephyr_inclusion

end FiveSeedForest
