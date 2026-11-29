import UnitaryNewPrimes
import UnitaryTwoSurvey
namespace UnitaryPool.Two

/-- Two odd prime divisors can have arbitrary sizes and exponents. Every other
odd prime divisor is simple and drawn from the eleven primes in Wall's number. -/
theorem five_known_iff_two (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ twoExceptions n) ↔
      n∈[6,60,90,87360,146361946186458562560000] :=
  classification_of_survey all_subsets_checked n

/-- Any further example must have three distinct odd primes which are repeated or outside Wall's support. -/
theorem three_unusual_primes {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (new : n∉[6,60,90,87360,146361946186458562560000]) :
    3≤(exceptionalPrimes n).card := three_if_new all_subsets_checked h new

/-- On the one-repeated-prime branch, two simple primes outside the pool are forced. -/
theorem two_outside_new {n z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (new : n∉[6,60,90,87360,146361946186458562560000]) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ 17≤p ∧ 23≤q ∧ p∉UnitaryPool.pool ∧ q∉UnitaryPool.pool ∧
        n.factorization p=1 ∧ n.factorization q=1 ∧ 391≤p*q ∧ p*q∣n :=
  two_simple_outside all_subsets_checked h hs new
end UnitaryPool.Two
