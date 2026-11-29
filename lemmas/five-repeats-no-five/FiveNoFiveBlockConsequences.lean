import FiveNoFiveSplitOrders
namespace FiveNoFive
open Finset FermatSquarefree

private theorem reduced_block_dvd {n p k : ℕ} {S : Finset ℕ} (D : Data n S)
    (hp : p.Prime) (pa : p∣padicValNat 2 n) (hk : k.Prime) (kp : k∣p-2) :
    block k∣block p+1 := by
  have res := index_one_mod_six D hp pa
  have pos := hp.two_le
  have od : Odd (p-2) := Nat.odd_iff.mpr (by omega)
  have ko := Nat.odd_iff.mp (od.of_dvd_nat kp)
  have ep := prime_block_formula hp (by omega)
  have ek := prime_block_formula hk (by omega)
  have step : 2^p=4*2^(p-2) := by
    conv_lhs => rw [show p=2+(p-2) by omega,pow_add]
    rfl
  have eq : 3*(block p+1)=4*(2^(p-2)+1) := by omega
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
  rw [ek,eq]
  exact (OddFiveSeeds.odd_divisor_seed (b:=2) od kp).trans (dvd_mul_left _ _)

theorem prime_block_predecessor_primes {n p k : ℕ} {S : Finset ℕ} (D : Data n S)
    (hp : p.Prime) (pa : p∣padicValNat 2 n) (pr : (block p).Prime)
    (hk : k.Prime) (kp : k∣p-2) : k=5 ∨ k%6=1 := by
  have pm := index_one_mod_six D hp pa
  have hi := hp.two_le
  have od : Odd (p-2) := Nat.odd_iff.mpr (by omega)
  have ko := Nat.odd_iff.mp (od.of_dvd_nat kp)
  have kn3 : ¬3∣k := fun h => (show ¬3∣p-2 by omega) (h.trans kp)
  by_cases k5 : k=5
  · exact Or.inl k5
  apply Or.inr
  by_contra bad
  have km : k%6=5 := by omega
  have v : (2:ZMod 9)^k=(2:ZMod 9)^5 := by
    conv_lhs => rw [←Nat.mod_add_div k 6,pow_add,pow_mul,show (2:ZMod 9)^6=1 by decide,one_pow,mul_one,km]
  have nine := (ZMod.natCast_eq_natCast_iff' (2^k) 5 9).mp (by push_cast;rw [v];decide)
  have eq := prime_block_formula hk (by omega)
  have res : block k%3=2 := by omega
  obtain ⟨z,zp,zb,zr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 (block k) res
  have oddB := block_mod_eight k (od.of_dvd_nat kp) hk.squarefree
  have z2 : z≠2 := by rintro rfl;omega
  have zq := zb.trans (reduced_block_dvd D hp pa hk kp)
  obtain ⟨oq,_,_,_⟩ := prime_block_shift D hp pa pr
  obtain ⟨qn,q2,qs⟩ := mem_filter.mp oq
  have zn := ordinary_successor D pr q2 qs (Nat.dvd_of_mem_primeFactors qn) zp z2 zq
  have zs : z∈S := by by_contra outside; exact bad_residue D zp z2 zr outside zn
  have zi := index_order (od.of_dvd_nat kp) (zb.trans (block_dvd hk.pos))
  have alt : z=11 ∨ z=17 ∨ z=41 ∨ z=53 := by
    rcases D.shape with h|h <;> rw [h] at zs <;> simp only [mem_insert,mem_singleton] at zs <;> omega
  rcases alt with rfl|rfl|rfl|rfl
  · rw [order_11] at zi
    exact k5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hk).mp zi).symm
  all_goals first | rw [order_17] at zi | rw [order_41] at zi | rw [order_53] at zi
  all_goals omega

theorem prime_block_index_coprime {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (hp : p.Prime) (pa : p∣padicValNat 2 n) (pr : (block p).Prime) :
    Nat.Coprime (p-2) (padicValNat 2 n) := by
  apply Nat.coprime_of_dvd'
  intro k hk kp ka
  have kr := index_one_mod_six D hk ka
  have oddB := block_mod_eight k (Nat.odd_iff.mpr (by omega)) hk.squarefree
  obtain ⟨z,zp,zb⟩ := Nat.exists_prime_and_dvd (show block k≠1 by omega)
  have z2 : z≠2 := by rintro rfl;omega
  have za := zb.trans ((block_dvd hk.pos).trans (binary_lift D ka))
  have other := zb.trans (reduced_block_dvd D hp pa hk kp)
  obtain ⟨oq,_,_,_⟩ := prime_block_shift D hp pa pr
  obtain ⟨qn,q2,qs⟩ := mem_filter.mp oq
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect D.perfect,D.perfect.2.ne'⟩
  apply False.elim (separated D two qn q2.symm zp z2 (fun s => repeated_avoids_seed D s za) ?_ ?_)
  · simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using za
  · simpa only [simple D pr q2 (Nat.dvd_of_mem_primeFactors qn) qs,pow_one,Nat.add_comm 1] using other

theorem six_large_of_low_eleven {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (e11 : n.factorization 11=2) :
    6 ≤ (large (ordinary n S) 131071).card := by
  let R := S.erase 11
  have sub : R⊆S := erase_subset .. 
  have not2 : 2∉R := fun h => ((D.repeated 2).mp (sub h)).2.1 rfl
  have bases : insert 2 R ⊆ n.primeFactors := by
    intro p pm
    rcases mem_insert.mp pm with rfl|mem
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect D.perfect,D.perfect.2.ne'⟩
    · exact mem_of_repeated D (sub mem)
  have dis : Set.PairwiseDisjoint (↑(insert 2 R)) (largeSource n S) := by
    intro p pm r rm ne
    apply disjoint_left.mpr
    intro q qp qr
    obtain ⟨qo,_,dv⟩ := mem_filter.mp qp
    obtain ⟨qn,q2,qs⟩ := mem_filter.mp qo
    exact separated D (bases pm) (bases rm) ne (Nat.prime_of_mem_primeFactors qn) q2 qs dv (mem_filter.mp qr).2.2
  have below : (insert 2 R).biUnion (largeSource n S) ⊆ large (ordinary n S) 131071 := by
    intro q qm
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp qm
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have cap := card_le_card below
  rw [card_biUnion dis,sum_insert not2] at cap
  have fixed : R.card ≤ ∑p∈R,(largeSource n S p).card := by
    rw [card_eq_sum_ones R]
    apply sum_le_sum
    intro p pm
    have zp := ((D.repeated p).mp (sub pm)).1
    have ep := zp.factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_repeated D (sub pm)))
    have positive := Nat.ordCompl_pos 2 ep.ne'
    have base : 1≤(ordCompl[2] (n.factorization p)).divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,positive.ne'⟩⟩
    exact base.trans
      (repeated_source_count D big h13 (sub pm) (repeat_multiple D h13 (sub pm) (Or.inl (mem_erase.mp pm).1)))
  have sz : R.card=4 := by rcases D.shape with h|h <;> dsimp [R] <;> rw [h] <;> decide
  have binary := two_large_binary_of_low_eleven D big h13 e11
  omega

end FiveNoFive
#print axioms FiveNoFive.prime_block_predecessor_primes
#print axioms FiveNoFive.prime_block_index_coprime
#print axioms FiveNoFive.six_large_of_low_eleven
