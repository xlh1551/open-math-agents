import FiveNoFiveExtendedRoots
import MultiRepeatProfile
import EvenFiveGenericOrders

namespace FiveNoFive
open Finset

def largeSource (n : ℕ) (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (ordinary n S).filter (fun q => 131071<q ∧ q∣1+p^n.factorization p)

theorem repeated_source_count {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pm : p∈S) (high : 512∣n.factorization p) :
    (ordCompl[2] (n.factorization p)).divisors.card ≤ (largeSource n S p).card := by
  let e := n.factorization p
  let s := e.factorization 2
  let u := ordCompl[2] e
  have hp := (D.repeated p).mp pm
  have ep : 0<e := hp.1.factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_repeated D pm))
  have ev : 2∣e := (by decide : 2∣512).trans high
  have sp : 0<s := Nat.prime_two.factorization_pos_of_dvd ep.ne' ev
  have odd : Odd u := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two ep.ne' (even_iff_two_dvd.mp h))
  have eq : e=2^s*u := (Nat.ordProj_mul_ordCompl_eq_self e 2).symm
  have p4 : 4≤p := by
    rcases D.shape with h|h <;> rw [h] at pm <;> simp only [mem_insert,mem_singleton] at pm <;> omega
  apply (MultiRepeat.divisor_count D.perfect (mem_of_repeated D pm) p4 sp odd eq).trans
  apply card_le_card
  intro q qm
  obtain ⟨qn,dv,hit⟩ := mem_filter.mp qm
  have qp := Nat.prime_of_mem_primeFactors qn
  have q2 : q≠2 := by
    rintro rfl
    have low : 2≤2^(s+1) := by rw [pow_succ]; have := Nat.two_pow_pos s; omega
    have top := Nat.le_of_dvd (by decide : 0<2-1) dv
    omega
  have hit' : q∣1+p^n.factorization p := by simpa only [Nat.add_comm 1] using hit
  have ns := fun qs => repeated_misses_support D (Or.inl h13) pm qs hit'
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨qn,q2,ns⟩, (high_repeat_factor D big h13 pm high qp q2 hit'),hit'⟩

private theorem low_binary_card {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    ((2^(padicValNat 2 n)+1).primeFactors.filter (·≤100000)).card ≤ 2 := by
  let a := padicValNat 2 n
  let L := (2^a+1).primeFactors.filter (·≤100000)
  have hits (q : ℕ) (mem : q∈L) :
      q=3 ∨ (q=43 ∧ 7∣a) ∨ (q=11923 ∧ 1987∣a) := by
    obtain ⟨qm,small⟩ := mem_filter.mp mem
    obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp qm
    have q2 : q≠2 := by
      rintro rfl
      have res := D.residue
      have hi : 0<a := by dsimp [a];omega
      have two := dvd_pow_self 2 hi.ne'
      omega
    exact (exact_binary_primes D qp q2 small).mp dv
  by_cases se : 7∣a
  · have sub : L⊆{3,43} := by
      intro q qm
      rcases hits q qm with rfl|⟨rfl,_⟩|⟨_,extra⟩ <;> first | decide | exact (exclusive_binary_indices D ⟨se,extra⟩).elim
    exact (card_le_card sub).trans (by decide)
  · have sub : L⊆{3,11923} := by
      intro q qm
      rcases hits q qm with rfl|⟨_,extra⟩|⟨rfl,_⟩ <;> first | decide | exact (se extra).elim
    exact (card_le_card sub).trans (by decide)

theorem binary_source_count {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    max 1 ((padicValNat 2 n).divisors.card-2) ≤ (largeSource n S 2).card := by
  let a := padicValNat 2 n
  let P := (2^a+1).primeFactors
  let L := P.filter (·≤131071)
  let H := P.filter (fun q => ¬q≤131071)
  have bins : H⊆largeSource n S 2 := by
    intro q hq
    obtain ⟨qm,cut⟩ := mem_filter.mp hq
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp qm
    have not2 : q≠2 := by omega
    have dv : q∣1+2^n.factorization 2 := by simpa only [a,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using div
    have qn := to_n pr not2 (div.trans (seed D))
    have outside := fun s => repeated_avoids_seed D s div
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,qn,D.perfect.2.ne'⟩,not2,outside⟩,by omega,dv⟩
  have hi := card_le_card bins
  have res := D.residue
  have odd : Odd a := Nat.odd_iff.mpr (by dsimp [a];omega)
  have c := OddFiveSeeds.divisor_count_le_seed (EvenFiveOrders.binary_primitive odd (seed_squarefree D))
  have old : a.divisors.card≤P.card := c.trans (card_le_card (erase_subset _ _))
  have eqLow : L = (2^a+1).primeFactors.filter (·≤100000) := extended_root_filter D big h13
  have low : L.card≤2 := eqLow ▸ low_binary_card D
  have sum : L.card+H.card=P.card := card_filter_add_card_filter_not .. 
  change max 1 (a.divisors.card-2) ≤ (largeSource n S 2).card
  refine max_le ?_ (by omega)
  apply (show 1≤H.card from ?_).trans hi
  by_contra! empty
  have hs : H=∅ := card_eq_zero.mp (by omega)
  have eq : L=P := by
    apply Finset.filter_eq_self.mpr
    intro p pm
    by_contra hh
    exact Finset.notMem_empty p (hs ▸ (show p∈H from mem_filter.mpr ⟨pm,hh⟩))
  have cases := possible_small_products D
  rw [←extended_root_filter D big h13] at cases
  change ((∏ q∈L,q)=3 ∨ (∏ q∈L,q)=129 ∨ (∏ q∈L,q)=35769) at cases
  rw [eq,Nat.prod_primeFactors_of_squarefree (seed_squarefree D)] at cases
  change 2^a+1=3 ∨ 2^a+1=129 ∨ 2^a+1=35769 at cases
  have grow := Nat.pow_le_pow_right (by decide : 0<2) big
  change 2^25≤2^a at grow
  norm_num1 at grow
  omega

theorem combined_source_budget {n : ℕ} {S R : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (inside : R⊆S)
    (high : ∀p∈R, 512∣n.factorization p) :
    max 1 ((padicValNat 2 n).divisors.card-2) +
      (∑p∈R,(ordCompl[2] (n.factorization p)).divisors.card) ≤ (large (ordinary n S) 131071).card := by
  have not2 : 2∉R := fun h => ((D.repeated 2).mp (inside h)).2.1 rfl
  have bases : insert 2 R ⊆ n.primeFactors := by
    intro p pm
    rcases mem_insert.mp pm with rfl|mem
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect D.perfect,D.perfect.2.ne'⟩
    · exact mem_of_repeated D (inside mem)
  have dis : Set.PairwiseDisjoint (↑(insert 2 R)) (largeSource n S) := by
    intro p pm r rm ne
    apply disjoint_left.mpr
    intro q qp qr
    obtain ⟨qo,_,dv⟩ := mem_filter.mp qp
    obtain ⟨qn,q2,qs⟩ := mem_filter.mp qo
    exact separated D (bases pm) (bases rm) ne (Nat.prime_of_mem_primeFactors qn) q2 qs dv (mem_filter.mp qr).2.2
  have sub : (insert 2 R).biUnion (largeSource n S) ⊆ large (ordinary n S) 131071 := by
    intro q qm
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp qm
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have all := card_le_card sub
  rw [card_biUnion dis,sum_insert not2] at all
  exact (Nat.add_le_add (binary_source_count D big h13) (sum_le_sum (fun p hp => repeated_source_count D big h13 (inside hp) (high p hp)))).trans all

end FiveNoFive
#print axioms FiveNoFive.combined_source_budget
