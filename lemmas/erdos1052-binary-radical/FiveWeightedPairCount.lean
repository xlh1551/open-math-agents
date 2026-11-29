import FivePowerPairBudget
namespace FivePairPowers
open Finset FiveBothSemi FiveNoFive

/-- Sum v_p(a)v_r(a) over unordered pairs in the 3 mod 4 class. -/
def pairWeight (a : ℕ) := ∑s∈(threeModFour a).powersetCard 2, ∏p∈s,a.factorization p

theorem weight_le_card {a : ℕ} (nz : a≠0) : pairWeight a≤(powerPairs a).card := by
  classical
  let X := (threeModFour a).powersetCard 2
  have each (s : Finset ℕ) (sm : s∈X) : (∏p∈s,a.factorization p)≤
      ((powerPairs a).filter (fun d => d.primeFactors=s)).card := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp sm
    obtain ⟨p,r,ne,rfl⟩ := card_eq_two.mp card
    obtain ⟨pm,p4⟩ := mem_filter.mp (sub (show p∈({p,r}:Finset ℕ) by simp))
    obtain ⟨rm,r4⟩ := mem_filter.mp (sub (show r∈({p,r}:Finset ℕ) by simp))
    have pp := Nat.prime_of_mem_primeFactors pm
    have rp := Nat.prime_of_mem_primeFactors rm
    let i := a.factorization p
    let j := a.factorization r
    have cp : Nat.Coprime (p^i) (r^j) := (((Nat.coprime_primes pp rp).mpr ne).pow_left _).pow_right _
    have da := cp.mul_dvd_of_dvd_of_dvd ((pp.pow_dvd_iff_le_factorization nz).mpr le_rfl)
      ((rp.pow_dvd_iff_le_factorization nz).mpr le_rfl)
    simpa [ne,i,j] using rectangle_fiber nz pp rp ne p4 r4 da
  calc pairWeight a ≤ ∑s∈X, ((powerPairs a).filter (fun d => d.primeFactors=s)).card :=
         sum_le_sum each
       _ = ((powerPairs a).filter (fun d => d.primeFactors∈X)).card :=
         sum_card_fiberwise_eq_card_filter _ _ _
       _ ≤ _ := card_le_card (filter_subset ..)

theorem weighted_large_primes {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2) :
    let a := padicValNat 2 n
    (highOrderIndices a).card+(a.primeFactors.erase 7).card+pairWeight a+4 ≤
      (large (ordinary n S) billionThreshold).card := by
  have upper := low_power_count D big h13 low
  have lower := weight_le_card (a:=padicValNat 2 n) (by omega)
  dsimp only at upper ⊢
  omega
end FivePairPowers
#print axioms FivePairPowers.weighted_large_primes
