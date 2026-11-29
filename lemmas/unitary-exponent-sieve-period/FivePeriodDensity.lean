import FivePeriodTable
import FivePeriodArithmetic
import FivePeriodDensityGeneral

namespace FiveLeafProduct

private theorem primes_from {rows : List (ℕ×ℕ)} (h : rows.all periodValid=true) :
    ∀ p∈(2::3::rows.map Prod.fst), Nat.Prime p := by
  intro p mem
  simp only [List.mem_cons,List.mem_map] at mem
  rcases mem with rfl|rfl|⟨⟨d,q⟩,r,rfl⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact (periodValid_sound (List.all_eq_true.mp h (d,q) r)).1

theorem required_gcd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    binarySievePeriod.gcd (padicValNat 2 n)=2 := by
  apply gcd_from_exclusions forbiddenOddPrimes _ (binary_residue_unconditional h hs res big large)
  intro p hp
  obtain ⟨prime,_,off⟩ := forbidden_primes_coprime h hs res big large p hp
  exact ⟨prime,off⟩

/-- In each period the necessary congruences leave strictly less than 5.37%
of all binary exponents. This counts possible exponents, not perfect numbers. -/
theorem finite_binary_sieve_density (a : ℕ) :
    forbiddenOddPrimes.length=785 ∧
    10000*((Finset.Ico a (a+binarySievePeriod)).filter (fun m => binarySievePeriod.gcd m=2)).card
      <537*binarySievePeriod := by
  have primes : ∀ p∈(2::forbiddenOddPrimes), Nat.Prime p := @primes_from periodRows periodRows_correct
  have count := period_count a forbiddenOddPrimes period_arithmetic.1 primes
  change ((Finset.Ico a (a+binarySievePeriod)).filter (fun m => binarySievePeriod.gcd m=2)).card=_ at count
  exact ⟨period_arithmetic.2.1, (congrArg (10000*·) count).trans_lt period_arithmetic.2.2⟩

end FiveLeafProduct
