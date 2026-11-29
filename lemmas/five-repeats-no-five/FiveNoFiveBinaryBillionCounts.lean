import FiveNoFiveBinaryBillionBridge
namespace FiveNoFive
open Finset

theorem billion_binary_count_from_coverage (checked : FiveBinaryBillionGrid.IndexRange 1777 71000)
    {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    ((padicValNat 2 n).primeFactors.erase 7).card ≤ (aboveBillion n S 2).card := by
  classical
  let T := aboveBillion n S 2
  let key (q : ℕ) := orderOf (2:ZMod q)/2
  have sub : (padicValNat 2 n).primeFactors.erase 7 ⊆ T.image key := by
    intro p pm
    obtain ⟨p7,m⟩ := mem_erase.mp pm
    obtain ⟨pp,pa,_⟩ := Nat.mem_primeFactors.mp m
    obtain ⟨q,oq,hi,hit,ord⟩ := billion_binary_index_from_coverage checked D pp pa p7
    have dv : q∣1+2^n.factorization 2 := by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using hit
    apply mem_image.mpr
    refine ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨oq,hi⟩,dv⟩,?_⟩
    dsimp [key]
    rw [ord,Nat.mul_comm,Nat.mul_div_cancel _ (by decide : 0<2)]
  exact (card_le_card sub).trans card_image_le

theorem count_binary_with_billion_sources {n : ℕ} {S R : Finset ℕ} (D : Data n S)
    (sub : R⊆S) (roots : ∀z∈R,(aboveBillion n S z).Nonempty) :
    (aboveBillion n S 2).card+R.card ≤ (large (ordinary n S) billionThreshold).card := by
  have n2 : 2∉R := fun h => ((D.repeated 2).mp (sub h)).2.1 rfl
  have bases : insert 2 R ⊆ n.primeFactors := by
    intro p pm
    rcases mem_insert.mp pm with rfl|mem
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect D.perfect,D.perfect.2.ne'⟩
    · exact mem_of_repeated D (sub mem)
  have dis : Set.PairwiseDisjoint (↑(insert 2 R)) (aboveBillion n S) := by
    intro z zm u um ne
    apply disjoint_left.mpr
    intro q hz hu
    obtain ⟨qn,q2,qs⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1
    exact separated D (bases zm) (bases um) ne (Nat.prime_of_mem_primeFactors qn) q2 qs
      (mem_filter.mp hz).2 (mem_filter.mp hu).2
  have within : (insert 2 R).biUnion (aboveBillion n S) ⊆ large (ordinary n S) billionThreshold := by
    intro q qm
    obtain ⟨_,_,hit⟩ := mem_biUnion.mp qm
    exact (mem_filter.mp hit).1
  have sz := card_le_card within
  rw [card_biUnion dis,sum_insert n2] at sz
  apply le_trans _ sz
  apply Nat.add_le_add_left
  calc R.card = ∑_z∈R,1 := card_eq_sum_ones _
       _ ≤ _ := sum_le_sum fun z zm => card_pos.mpr (roots z zm)

theorem billion_counts_from_coverage (checked : FiveBinaryBillionGrid.IndexRange 1777 71000)
    {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    5≤(large (ordinary n S) billionThreshold).card ∧
    ((4∣n.factorization 11 ∨ 73453∣1+11^n.factorization 11) →
      6≤(large (ordinary n S) billionThreshold).card) := by
  obtain ⟨p,pp,pa,p7⟩ := other_prime_index D big
  have non : 1≤((padicValNat 2 n).primeFactors.erase 7).card := card_pos.mpr
    ⟨p,mem_erase.mpr ⟨p7,Nat.mem_primeFactors.mpr ⟨pp,pa,by omega⟩⟩⟩
  have base := non.trans (billion_binary_count_from_coverage checked D)
  constructor
  · have sz : (S.erase 11).card=4 := by rcases D.shape with h|h <;> rw [h] <;> decide
    have bound := count_binary_with_billion_sources D (erase_subset 11 S)
      (fun z zm => billion_source_except_eleven D h13 (mem_of_mem_erase zm) (mem_erase.mp zm).1)
    omega
  · intro cond
    have sz : S.card=5 := by rcases D.shape with h|h <;> rw [h] <;> decide
    have roots (z : ℕ) (m : z∈S) : (aboveBillion n S z).Nonempty := by
      by_cases eq : z=11
      · subst z
        exact cond.elim (eleven_billion_of_four D h13) (eleven_billion_of_73453 D big h13)
      · exact billion_source_except_eleven D h13 m eq
    have b := count_binary_with_billion_sources D (Subset.rfl) roots
    omega
end FiveNoFive
#print axioms FiveNoFive.billion_counts_from_coverage
