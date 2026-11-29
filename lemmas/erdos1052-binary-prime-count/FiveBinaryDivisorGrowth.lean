import FiveWeightedPairCount
namespace FiveBinaryDivisorGrowth
open FiveNoFive FivePairPowers Finset FermatSquarefree

/-- Count prime divisors of the binary factor itself, at every subexponent. -/
theorem divisor_growth {n b : ℕ} {S : Finset ℕ} (D : Data n S) (ba : b∣padicValNat 2 n) :
    b.divisors.card + pairWeight b ≤ (2^b+1).primeFactors.card := by
  classical
  have res := D.residue
  have odd := (Nat.odd_iff.mpr (show padicValNat 2 n%2=1 by omega)).of_dvd_nat ba
  have bz : b≠0 := by obtain ⟨t,ht⟩ := odd;omega
  have sf := (seed_squarefree D).squarefree_of_dvd (binary_lift D ba)
  let F := (2^b+1).primeFactors
  let index (q : ℕ) := orderOf (2:ZMod q)/2
  let fiber (d : ℕ) := F.filter (fun q => index q=d)
  let J := powerPairs b
  have sub : J⊆b.divisors := by
    intro d m
    exact mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp m).1)
  have one (d : ℕ) (m : d∈b.divisors) : 1≤(fiber d).card := by
    obtain ⟨q,qp,_,div,order⟩ := EvenFiveOrders.binary_primitive odd sf d (Nat.dvd_of_mem_divisors m)
    change orderOf (2:ZMod q)=2*d at order
    apply card_pos.mpr
    exact ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,div,Nat.succ_ne_zero _⟩,by simp [index,order]⟩⟩
  have two (d : ℕ) (jm : d∈J) : 2≤(fiber d).card := by
    have db := Nat.dvd_of_mem_divisors (sub jm)
    obtain ⟨_,p,r,i,j,pp,rp,ne,p4,r4,rfl⟩ := mem_filter.mp jm
    have pos := Nat.mul_pos (pow_pos pp.pos (i+1)) (pow_pos rp.pos (j+1))
    have dv := (block_dvd pos).trans (OddFiveSeeds.odd_divisor_seed (b:=2) odd db)
    apply (split_of_four D pos (db.trans ba) (block_mod p r i j pp rp ne p4 r4)).trans
    apply card_le_card
    intro q qm
    obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp qm
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,div.trans dv,Nat.succ_ne_zero _⟩,
      by simp [index,block_order qp div db odd sf]⟩
  have sumBound := sum_le_sum (s:=b.divisors) (f:=fun d => 1+(if d∈J then 1 else 0))
    (g:=fun d => (fiber d).card) (fun d dm => by
      by_cases dj : d∈J
      · simpa [dj] using two d dj
      · simpa [dj] using one d dm)
  rw [sum_add_distrib] at sumBound
  have extras : b.divisors.filter (·∈J)=J := by ext d;simp only [mem_filter];exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  have left : b.divisors.card+J.card≤∑d∈b.divisors,(fiber d).card := by
    simpa only [sum_const, smul_eq_mul, mul_one, sum_boole,extras,Nat.cast_id] using sumBound
  have fibers : (∑d∈b.divisors,(fiber d).card)=(F.filter (fun q => index q∈b.divisors)).card :=
    sum_card_fiberwise_eq_card_filter _ _ _
  rw [fibers] at left
  exact (Nat.add_le_add_left (weight_le_card bz) _).trans (left.trans (card_le_card (filter_subset ..)))
end FiveBinaryDivisorGrowth
#print axioms FiveBinaryDivisorGrowth.divisor_growth
