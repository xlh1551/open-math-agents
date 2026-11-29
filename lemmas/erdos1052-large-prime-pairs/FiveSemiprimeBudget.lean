import FiveSemiprimeDirect
namespace FiveBothSemi
open Finset FiveNoFive FermatSquarefree
set_option maxHeartbeats 1500000

/-- Pick two different prime divisors of the exponent, both 3 modulo 4. -/
def threeModFour (a : ℕ) := a.primeFactors.filter (fun p => p%4=3)
private def pairValue (s : Finset ℕ) := ∏p∈s,p
private theorem pair_profile {a : ℕ} {s : Finset ℕ} (sm : s∈(threeModFour a).powersetCard 2) :
    ∃p r, p.Prime ∧ r.Prime ∧ p≠r ∧ p%4=3 ∧ r%4=3 ∧ s={p,r} ∧
       pairValue s=p*r ∧ p*r∣a := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp sm
  obtain ⟨p,r,ne,rfl⟩ := card_eq_two.mp card
  obtain ⟨pm,p4⟩ := mem_filter.mp (sub (show p∈({p,r}:Finset ℕ) by simp))
  obtain ⟨rm,r4⟩ := mem_filter.mp (sub (show r∈({p,r}:Finset ℕ) by simp))
  obtain ⟨pp,pa,_⟩ := Nat.mem_primeFactors.mp pm
  obtain ⟨rp,ra,_⟩ := Nat.mem_primeFactors.mp rm
  exact ⟨p,r,pp,rp,ne,p4,r4,rfl,by simp [pairValue,ne],
    ((Nat.coprime_primes pp rp).mpr ne).mul_dvd_of_dvd_of_dvd pa ra⟩

private theorem recover_pair {a : ℕ} {s : Finset ℕ} (sm : s∈(threeModFour a).powersetCard 2) :
    (pairValue s).primeFactors=s := by
  obtain ⟨p,r,pp,rp,_,_,_,eq,val,_⟩ := pair_profile sm
  rw [val,Nat.primeFactors_mul pp.ne_zero rp.ne_zero,pp.primeFactors,rp.primeFactors,eq]
  simp

private theorem large_block_subset {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dp : 0<d) (da : d∣padicValNat 2 n) :
    large (block d).primeFactors billionThreshold ⊆ orderFamily n S d := by
  intro q qm
  obtain ⟨base,gt⟩ := mem_filter.mp qm
  obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp base
  have hit := div.trans ((block_dvd dp).trans (binary_lift D da))
  have n2 : q≠2 := by change 1000000000<q at gt;omega
  have om : q∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨qp,to_n qp n2 (hit.trans (seed D)),D.perfect.2.ne'⟩,n2,fun qs => repeated_avoids_seed D qs hit⟩
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  exact mem_orderFamily.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨om,gt⟩,by
    simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using hit⟩,
    block_order qp div da odd (seed_squarefree D),Or.inl rfl⟩

/-- Each unordered pair of prime divisors that are 3 mod 4 forces a separate
additional prime above a billion, beyond the existing prime-divisor budget. -/
theorem low_pair_count {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2) :
    let a := padicValNat 2 n
    (highOrderIndices a).card+(a.primeFactors.erase 7).card+
      (threeModFour a).card.choose 2+4 ≤ (large (ordinary n S) billionThreshold).card := by
  classical
  let a := padicValNat 2 n
  let P := a.primeFactors.erase 7
  let pairs := (threeModFour a).powersetCard 2
  let J := pairs.image pairValue
  have nz : a≠0 := by dsimp [a];omega
  have sub : P∪J⊆highOrderIndices a := by
    intro d dm
    rcases mem_union.mp dm with pm|jm
    · obtain ⟨n7,mem⟩ := mem_erase.mp pm
      obtain ⟨pp,da,_⟩ := Nat.mem_primeFactors.mp mem
      exact mem_erase.mpr ⟨n7,mem_erase.mpr ⟨pp.ne_one,Nat.mem_divisors.mpr ⟨da,nz⟩⟩⟩
    · obtain ⟨T,tm,rfl⟩ := mem_image.mp jm
      obtain ⟨p,r,pp,rp,_,_,_,_,val,da⟩ := pair_profile tm
      have np := Nat.not_prime_mul pp.ne_one rp.ne_one
      rw [val]
      have h7 : p*r≠7 := fun h => np (h ▸ (by decide : Nat.Prime 7))
      have gt := Nat.mul_le_mul pp.two_le rp.two_le
      exact mem_erase.mpr ⟨h7,mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨da,nz⟩⟩⟩
  have two (d : ℕ) (dm : d∈P∪J) : 2≤(orderFamily n S d).card := by
    rcases mem_union.mp dm with pm|jm
    · obtain ⟨n7,mem⟩ := mem_erase.mp pm
      obtain ⟨pp,da,_⟩ := Nat.mem_primeFactors.mp mem
      exact orderFamily_two_all_primes D big h13 low (FiveSparseKeys.enclosure D big h13 low) pp da n7
    · obtain ⟨T,tm,rfl⟩ := mem_image.mp jm
      obtain ⟨p,r,pp,rp,ne,p4,r4,_,val,da⟩ := pair_profile tm
      rw [val]
      exact (low_two_direct D big h13 low pp rp ne p4 r4 da).trans
        (card_le_card (large_block_subset D (Nat.mul_pos pp.pos rp.pos) da))
  have dis : Disjoint P J := by
    apply disjoint_left.mpr
    intro d dm jm
    have pr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase dm)
    obtain ⟨T,tm,rfl⟩ := mem_image.mp jm
    obtain ⟨p,r,pp,rp,_,_,_,_,val,_⟩ := pair_profile tm
    exact Nat.not_prime_mul pp.ne_one rp.ne_one (val ▸ pr)
  have inj : Set.InjOn pairValue (↑pairs) := by
    intro s sm t tm eq
    exact (recover_pair sm).symm.trans ((congrArg Nat.primeFactors eq).trans (recover_pair tm))
  have cnt := orderFamily_count D h13 sub two
  rw [card_union_of_disjoint dis,show J.card=pairs.card from card_image_of_injOn inj,
    show pairs.card=(threeModFour a).card.choose 2 from card_powersetCard ..] at cnt
  dsimp only
  change (highOrderIndices a).card+P.card+(threeModFour a).card.choose 2+4≤_
  simpa only [Nat.add_assoc] using cnt
end FiveBothSemi
#print axioms FiveBothSemi.low_pair_count
