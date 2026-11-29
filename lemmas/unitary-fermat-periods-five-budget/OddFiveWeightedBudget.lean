import OddFiveDoublePrimitive
namespace OddFiveSeeds

/-- Each prime power at least five in the binary exponent costs one
additional odd primitive divisor. -/
def primePowerBonus (t : ℕ) := (t.divisors.filter (fun d => 5≤d ∧ IsPrimePow d)).card

theorem weighted_seed_count {t : ℕ} (ht : Odd t) (seeds : PrimitiveSeeds 4 t)
    (extra : ℕ → Prop) [DecidablePred extra]
    (twice : ∀ d, d∣t → extra d → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣4^t+1 ∧ q∣4^t+1 ∧
      orderOf (4:ZMod p)=2*d ∧ orderOf (4:ZMod q)=2*d) :
    t.divisors.card+(t.divisors.filter extra).card ≤ ((4^t+1).primeFactors.erase 2).card := by
  classical
  let S := (4^t+1).primeFactors.erase 2
  let g (p : ℕ) := orderOf (4:ZMod p)/2
  let fiber (d : ℕ) := S.filter (fun p => g p=d)
  have oddseed : ¬2∣4^t+1 := by
    have tn : t≠0 := by have := Nat.odd_iff.mp ht; omega
    have hd := (by decide : 2∣4).trans (dvd_pow_self 4 tn)
    omega
  have in_fiber {p d : ℕ} (hp : p.Prime) (hs : p∣4^t+1) (o : orderOf (4:ZMod p)=2*d) :
      p∈fiber d := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨fun h => oddseed (h ▸ hs),Nat.mem_primeFactors.mpr ⟨hp,hs,Nat.succ_ne_zero _⟩⟩,?_⟩
    change orderOf (4:ZMod p)/2=d
    rw [o]; omega
  have cost (d : ℕ) (hd : d∈t.divisors) :
      1+(if extra d then 1 else 0)≤(fiber d).card := by
    have du := Nat.dvd_of_mem_divisors hd
    split_ifs with bonus
    · obtain ⟨p,q,hp,hq,ne,pseed,qseed,op,oq⟩ := twice d du bonus
      exact Finset.one_lt_card.mpr ⟨p,in_fiber hp pseed op,q,in_fiber hq qseed oq,ne⟩
    · obtain ⟨p,pp,_,pd,ord⟩ := seeds d du
      push_cast at ord
      exact Finset.card_pos.mpr ⟨p,in_fiber pp pd ord⟩
  calc t.divisors.card+(t.divisors.filter extra).card
         = ∑d∈t.divisors, (1+(if extra d then 1 else 0)) := by
           rw [Finset.sum_add_distrib]
           rw [Finset.card_filter]
           simp only [Finset.sum_const,smul_eq_mul,mul_one]
       _ ≤ ∑d∈t.divisors,(fiber d).card := Finset.sum_le_sum cost
       _ = (S.filter (fun p => g p∈t.divisors)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
       _ ≤ S.card := Finset.card_le_card (Finset.filter_subset ..)

theorem binary_weighted_count {t : ℕ} (ht : Odd t) (sq : Squarefree (4^t+1))
    (seeds : PrimitiveSeeds 4 t) :
    t.divisors.card+primePowerBonus t ≤ ((4^t+1).primeFactors.erase 2).card := by
  apply weighted_seed_count ht seeds (fun d => 5≤d ∧ IsPrimePow d)
  intro d hd bonus
  obtain ⟨r,k,pp,rfl⟩ := (isPrimePow_iff_pow_succ d).mp bonus.2
  exact two_primitive_primes ht sq (Nat.prime_iff.mpr pp) hd bonus.1

#print axioms binary_weighted_count
end OddFiveSeeds
