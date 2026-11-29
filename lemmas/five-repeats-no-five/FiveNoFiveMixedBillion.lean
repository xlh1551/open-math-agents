import FiveNoFiveBillionAll
import FiveNoFiveBigBinary

namespace FiveNoFive
open Finset

theorem mixed_billion_source_count {n : ℕ} {S R : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (sub : R⊆S) (roots : ∀z∈R,(aboveBillion n S z).Nonempty) :
    R.card+1≤(large (ordinary n S) 2500000).card := by
  obtain ⟨w,wo,wh,wb⟩ := binary_over_two_million D big
  have dis : Set.PairwiseDisjoint (↑R) (aboveBillion n S) := by
    intro z zm u um ne
    apply disjoint_left.mpr
    intro q hz hu
    obtain ⟨qn,q2,qs⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1
    exact separated D (mem_of_repeated D (sub zm)) (mem_of_repeated D (sub um)) ne
      (Nat.prime_of_mem_primeFactors qn) q2 qs (mem_filter.mp hz).2 (mem_filter.mp hu).2
  let U := R.biUnion (aboveBillion n S)
  have count : R.card≤U.card := by
    dsimp [U]
    rw [card_biUnion dis]
    calc R.card = ∑_z∈R,1 := card_eq_sum_ones _
         _ ≤ _ := sum_le_sum fun z zm => card_pos.mpr (roots z zm)
  have wm : w∉U := by
    intro h
    obtain ⟨z,zm,zq⟩ := mem_biUnion.mp h
    obtain ⟨wn,w2,ws⟩ := mem_filter.mp wo
    have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect D.perfect,D.perfect.2.ne'⟩
    have bin : w∣1+2^n.factorization 2 := by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using wb
    exact separated D (mem_of_repeated D (sub zm)) two ((D.repeated z).mp (sub zm)).2.1
      (Nat.prime_of_mem_primeFactors wn) w2 ws (mem_filter.mp zq).2 bin
  have within : insert w U ⊆ large (ordinary n S) 2500000 := by
    intro q qm
    rcases mem_insert.mp qm with rfl|h
    · exact mem_filter.mpr ⟨wo,wh⟩
    · obtain ⟨z,_,h⟩ := mem_biUnion.mp h
      obtain ⟨qo,qhi⟩ := mem_filter.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨qo,lt_trans (by decide : 2500000<billionThreshold) qhi⟩
  have size := card_le_card within
  rw [card_insert_of_notMem wm] at size
  omega

theorem five_over_two_million {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 5≤(large (ordinary n S) 2500000).card := by
  have sz : (S.erase 11).card=4 := by rcases D.shape with h|h <;> rw [h] <;> decide
  have h := mixed_billion_source_count D big (erase_subset 11 S)
    (fun _ zm => billion_source_except_eleven D h13 (mem_of_mem_erase zm) (mem_erase.mp zm).1)

  simpa only [sz] using h

end FiveNoFive
#print axioms FiveNoFive.five_over_two_million
