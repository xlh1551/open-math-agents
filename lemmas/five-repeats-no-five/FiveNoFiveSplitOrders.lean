import FiveNoFivePrimeBlocks
namespace FiveNoFive
open Finset FermatSquarefree

/-- Divisor indices for which one prime cannot account for the cyclotomic factor. -/
def doubleIndex (n d : ℕ) : Prop :=
  (∃p r : ℕ, p.Prime ∧ r.Prime ∧ p≠r ∧ p%4=3 ∧ r%4=3 ∧ d=p*r) ∨
  (d.Prime ∧ (¬5∣d-2 ∨ 25∣d-2 ∨ (25≤padicValNat 2 n ∧ 13∣n ∧ n.factorization 11=2 ∧ d≠7)))

theorem double_index_factors {n d : ℕ} {S : Finset ℕ} (D : Data n S) (dd : d∣padicValNat 2 n)
    (bonus : doubleIndex n d) : 2 ≤ (block d).primeFactors.card := by
  rcases bonus with ⟨p,r,pp,rp,ne,pr,rr,rfl⟩|⟨dp,h⟩
  · exact (pair_two_nontrivial_residues D pp rp ne pr rr dd).trans (card_le_card (filter_subset ..))
  have notPrime : ¬(block d).Prime := by
    intro prime
    obtain ⟨_,_,five,n25⟩ := prime_block_shift D dp dd prime
    rcases h with no|yes|⟨big,h13,e11,d7⟩
    · exact no five
    · exact n25 yes
    · exact d7 ((prime_block_only_seven D big h13 e11 dp dd).mp prime)
  have sq := (seed_squarefree D).squarefree_of_dvd ((block_dvd dp.pos).trans (binary_lift D dd))
  have many := fun h => notPrime (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨sq,h⟩)
  have res := index_one_mod_six D dp dd
  have m := block_mod_eight d (Nat.odd_iff.mpr (by omega)) dp.squarefree
  exact one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (show 2≤block d by omega)).mp many)

theorem split_order_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    let a := padicValNat 2 n
    letI := Classical.propDecidable
    a.divisors.card+(a.divisors.filter (doubleIndex n)).card ≤ (2^a+1).primeFactors.card := by
  classical
  let a := padicValNat 2 n
  let B := (2^a+1).primeFactors
  let ord (q : ℕ) := orderOf (2:ZMod q)/2
  let fiber (d : ℕ) := B.filter (fun q => ord q=d)
  have res := D.residue
  have odd : Odd a := Nat.odd_iff.mpr (by dsimp[a];omega)
  have cost (d : ℕ) (mem : d∈a.divisors) : 1+(if doubleIndex n d then 1 else 0) ≤ (fiber d).card := by
    have dd := Nat.dvd_of_mem_divisors mem
    have place {q : ℕ} (qp : q.Prime) (qb : q∣2^a+1) (o : orderOf (2:ZMod q)=2*d) : q∈fiber d := by
      apply mem_filter.mpr
      exact ⟨Nat.mem_primeFactors.mpr ⟨qp,qb,Nat.succ_ne_zero _⟩,by dsimp[ord];rw [o];omega⟩
    split_ifs with bonus
    · apply (double_index_factors D dd bonus).trans
      apply card_le_card
      intro q qm
      obtain ⟨qp,qb,_⟩ := Nat.mem_primeFactors.mp qm
      exact place qp (qb.trans ((block_dvd (Nat.pos_of_mem_divisors mem)).trans (binary_lift D dd)))
        (block_order qp qb dd odd (seed_squarefree D))
    · obtain ⟨q,qp,_,qb,qo⟩ := EvenFiveOrders.binary_primitive odd (seed_squarefree D) d dd
      push_cast at qo
      exact card_pos.mpr ⟨q,place qp qb qo⟩
  calc a.divisors.card+(a.divisors.filter (doubleIndex n)).card
      = ∑d∈a.divisors,(1+(if doubleIndex n d then 1 else 0)) := by rw [sum_add_distrib,card_filter];simp
    _ ≤ ∑d∈a.divisors,(fiber d).card := sum_le_sum cost
    _ = (B.filter (fun q => ord q∈a.divisors)).card := sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ B.card := card_le_card (filter_subset ..)

theorem other_prime_index {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) :
    ∃p : ℕ, p.Prime ∧ p∣padicValNat 2 n ∧ p≠7 := by
  by_contra! none
  rcases small_index_support D (fun p hp d => by rw [none p hp d];decide) with h|h|h
  · omega
  · omega
  · have wrong := none 1777 (by norm_num1) (by rw [h])
    omega

theorem two_large_binary_of_low_eleven {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (e11 : n.factorization 11=2) :
    2≤(largeSource n S 2).card := by
  obtain ⟨p,pp,pa,ne⟩ := other_prime_index D big
  have high : 1777≤p := by
    by_contra! lo
    rcases middle_prime_index D pp pa (by omega) with h|h <;> omega
  have count := double_index_factors D pa (Or.inr ⟨pp,Or.inr (Or.inr ⟨big,h13,e11,ne⟩)⟩)
  apply count.trans
  apply card_le_card
  intro q qm
  obtain ⟨qp,qb,_⟩ := Nat.mem_primeFactors.mp qm
  have hit := qb.trans ((block_dvd pp.pos).trans (binary_lift D pa))
  have res := D.residue
  have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have ord := block_order qp qb pa od (seed_squarefree D)
  have q2 : q≠2 := by
    rintro rfl
    have := dvd_pow_self 2 (show padicValNat 2 n≠0 by omega)
    omega
  have qn := to_n qp q2 (hit.trans (seed D))
  have ns := fun qs => repeated_avoids_seed D qs hit
  have param : q∣1+2^n.factorization 2 := by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using hit
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩,q2,ns⟩,?_,param⟩
  by_contra! low
  rcases extended_binary_primes D big h13 qp q2 low hit with rfl|rfl|rfl
  · have dv : orderOf (2:ZMod 3)∣2 := orderOf_dvd_of_pow_eq_one (by decide)
    rw [ord] at dv
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  · have dv : orderOf (2:ZMod 43)∣14 := orderOf_dvd_of_pow_eq_one (by decide)
    rw [ord] at dv
    have := Nat.le_of_dvd (by decide : 0<14) dv
    omega
  · have dv := (residual11923 D big h13 qn).2
    rw [e11] at dv
    omega

end FiveNoFive
#print axioms FiveNoFive.double_index_factors
#print axioms FiveNoFive.split_order_budget
#print axioms FiveNoFive.two_large_binary_of_low_eleven
