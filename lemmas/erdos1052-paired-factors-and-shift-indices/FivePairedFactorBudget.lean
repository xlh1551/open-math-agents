import FivePairedFactorCount
import FivefoldTotal
namespace FiveOrderSeparation
open FiveNoFive FiveSuccessorPool FivefoldPool FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 2700000

noncomputable def pairedWeight (d : ℕ) :=
  max 2 ((block d).primeFactors.card+(block (5*d)).primeFactors.card-1)

/-- The cost of a prime root grows with the actual number of distinct prime factors in its two companion blocks. -/
theorem root_factor_budget {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (high : 32≤p) (pr : (block p).Prime) :
    (∑d∈(((p-2)/5).divisors.erase 1),pairedWeight d)+1 ≤ (orderFamily n S p).card := by
  classical
  let u := (p-2)/5
  let I := u.divisors.erase 1
  obtain ⟨om,_,res,no5,base⟩ := prime_shift_profile D pp pa pr
  have no7 := seven_not_shift D pp pa pr
  have hit := shift_hit D pp pa pr
  let C := pairClass n S (block p)
  have fact (d : ℕ) (dm : d∈I) : pairedWeight d ≤ (C d).card := by
    obtain ⟨one,m⟩ := mem_erase.mp dm
    have du := Nat.dvd_of_mem_divisors m
    have pos := Nat.pos_of_mem_divisors m
    have many := paired_factor_count D big h13 om res no5 hit du (by omega)
    obtain ⟨q,qm,ordQ⟩ := all_divisor_orders D big h13 om res no5 base du one (fun h => no7 (h ▸ du))
    obtain ⟨r,rm,ordR⟩ := new_order_from D big h13 om res no5 no7 hit du one
      FivefoldPool.passpoolTree FivefoldOrders.exact_injective
    have ne : q≠r := by
      intro same
      rw [same,ordR] at ordQ
      omega
    have pair : ({q,r}:Finset ℕ)⊆C d := by
      intro x xm
      rcases mem_insert.mp xm with l|r'
      · subst x;exact mem_filter.mpr ⟨qm,Or.inl ordQ⟩
      · obtain rfl := mem_singleton.mp r';exact mem_filter.mpr ⟨rm,Or.inr ordR⟩
    have lc := card_le_card pair
    rw [card_pair ne] at lc
    exact max_le lc (by change _≤(pairClass n S (block p) d).card;omega)
  have dis : Set.PairwiseDisjoint (↑I) C := by
    intro d dm e em ne
    apply disjoint_left.mpr
    intro q qm rm
    have flip {s t : ℕ} (m : s∈I) (eq : s=5*t) : False :=
      no5 ((eq ▸ dvd_mul_right 5 t).trans (Nat.dvd_of_mem_divisors (mem_of_mem_erase m)))
    rcases (mem_filter.mp qm).2 with x|x <;> rcases (mem_filter.mp rm).2 with y|y
    · exact ne (x.symm.trans y)
    · exact flip dm (x.symm.trans y)
    · exact flip em (y.symm.trans x)
    · exact ne (by omega)
  have sub : I.biUnion C⊆aboveBillion n S (block p) := by
    intro q qm
    obtain ⟨d,_,m⟩ := mem_biUnion.mp qm
    exact (mem_filter.mp m).1
  have cost := (sum_le_sum fact).trans ((card_biUnion dis).ge.trans (card_le_card sub))
  exact (Nat.add_le_add_right cost 1).trans (family_from_children D pp pa high pr)

noncomputable def improvedWeight (a d : ℕ) := if 32≤d ∧ d.Prime ∧ (block d).Prime then
  (∑s∈(((d-2)/5).divisors.erase 1),pairedWeight s)+1 else familyCost a d

theorem all_factor_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) : let a:=padicValNat 2 n
    (∑d∈highOrderIndices a,improvedWeight a d)+(∑z∈S,(aboveBillion n S z).card)≤
      (large (ordinary n S) billionThreshold).card := by
  classical
  apply weighted_families D
  intro d dm
  have dv := Nat.dvd_of_mem_divisors (mem_of_mem_erase (mem_of_mem_erase dm))
  by_cases high : 32≤d ∧ d.Prime ∧ (block d).Prime
  · rw [improvedWeight,if_pos high]
    exact root_factor_budget D big h13 high.2.1 dv high.1 high.2.2
  · rw [improvedWeight,if_neg high,familyCost,if_neg high]
    by_cases h : d.Prime ∨ d∈FivePairPowers.powerPairs (padicValNat 2 n)
    · rw [if_pos h]
      rcases h with prime|pair
      · exact every_prime_family D big h13 prime dv (mem_erase.mp dm).1
      · obtain ⟨ix,p,r,i,j,pp,rp,ne,p4,r4,rfl⟩ := mem_filter.mp pair
        have many := FiveAllPowerPairs.two_large D big h13 pp rp ne p4 r4 dv
        apply many.trans
        apply card_le_card
        intro q qm
        obtain ⟨up,gt⟩ := mem_filter.mp qm
        have pos := Nat.mul_pos (pow_pos pp.pos (i+1)) (pow_pos rp.pos (j+1))
        obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp up
        have hit := qd.trans ((block_dvd pos).trans (binary_lift D dv))
        have q2 : q≠2 := by change 1000000000<q at gt;omega
        have om : q∈ordinary n S := mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨qp,to_n qp q2 (hit.trans (seed D)),D.perfect.2.ne'⟩,q2,fun h => repeated_avoids_seed D h hit⟩
        have od := D.residue
        exact mem_orderFamily.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨om,gt⟩,by
          simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using hit⟩,
          block_order qp qd dv (Nat.odd_iff.mpr (by omega)) (seed_squarefree D),Or.inl rfl⟩
    · rw [if_neg h]
      exact card_pos.mpr (orderFamily_nonempty D dm)
end FiveOrderSeparation
#print axioms FiveOrderSeparation.root_factor_budget
#print axioms FiveOrderSeparation.all_factor_budget
