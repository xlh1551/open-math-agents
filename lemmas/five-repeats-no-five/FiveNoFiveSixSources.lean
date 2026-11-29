import FiveNoFiveElevenPool
namespace FiveNoFive
open Finset

theorem six_large_of_thirteen {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    6 ≤ (large (ordinary n S) 131071).card := by
  rcases eleven_large_or_two D big h13 with eleven|low
  · have not2 : 2∉S := fun h => ((D.repeated 2).mp h).2.1 rfl
    have bases : insert 2 S ⊆ n.primeFactors := by
      intro p pm
      rcases mem_insert.mp pm with rfl|m
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect D.perfect,D.perfect.2.ne'⟩
      · exact mem_of_repeated D m
    have dis : Set.PairwiseDisjoint (↑(insert 2 S)) (largeSource n S) := by
      intro p pm r rm ne
      apply disjoint_left.mpr
      intro q qp qr
      obtain ⟨qo,_,dv⟩ := mem_filter.mp qp
      obtain ⟨qn,q2,qs⟩ := mem_filter.mp qo
      exact separated D (bases pm) (bases rm) ne (Nat.prime_of_mem_primeFactors qn) q2 qs dv (mem_filter.mp qr).2.2
    have below : (insert 2 S).biUnion (largeSource n S) ⊆ large (ordinary n S) 131071 := by
      intro q qm
      obtain ⟨p,_,hp⟩ := mem_biUnion.mp qm
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    have cap := card_le_card below
    rw [card_biUnion dis] at cap
    have per (p : ℕ) (pm : p∈insert 2 S) : 1≤(largeSource n S p).card := by
      rcases mem_insert.mp pm with rfl|sm
      · exact (le_max_left ..).trans (binary_source_count D big h13)
      by_cases eq : p=11
      · exact eq ▸ card_pos.mpr eleven
      have zp := ((D.repeated p).mp sm).1
      have ep := zp.factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_repeated D sm))
      have base : 1≤(ordCompl[2] (n.factorization p)).divisors.card :=
        card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(Nat.ordCompl_pos 2 ep.ne').ne'⟩⟩
      exact base.trans (repeated_source_count D big h13 sm (repeat_multiple D h13 sm (Or.inl eq)))
    have cnt : (insert 2 S).card=6 := by rcases D.shape with h|h <;> rw [h] <;> decide
    calc 6 = ∑_p∈insert 2 S,1 := cnt.symm.trans (card_eq_sum_ones _)
      _ ≤ _ := (sum_le_sum per).trans cap
  · exact six_large_of_low_eleven D big h13 low

end FiveNoFive
#print axioms FiveNoFive.six_large_of_thirteen
