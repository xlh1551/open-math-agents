import FourthNecessaryResidue
import FourthThreeResult
import FourthClosedInterval
import FourthWallWitness

namespace UnitaryFourthFree
/-- For the fourth power of five, the small exponents and all exponents divisible
by either three or five are classified. The five branch is also known from #39927. -/
theorem wall_for_three_or_five_or_small {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (case_m : padicValNat 2 n < 128 ∨ 3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n) :
    n = 146361946186458562560000 := by
  have h4 := necessary_residue h hs he
  by_cases hm : padicValNat 2 n < 128
  · exact Small.only_wall_below_128 h hs he hm h4
  have large := Nat.le_of_not_gt hm
  rcases case_m with small|three|five
  · exact (hm small).elim
  · exact (UnitaryFourth.All.excludes_three h hs he large h4 three).elim
  · have hd := (show 41 ∣ 4^5+1 by decide).trans (Seed.even_root (by decide : 5%2=1) five h4)
    rcases Seed.all_seed_primes h hs he large h4 (by decide : Nat.Prime 41) hd with a|b <;> omega

/-- Any further example in the fourth-power family has only large odd prime
divisors in its binary exponent; the largest open search is checking this last family. -/
theorem remaining_exponents {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (other : n ≠ 146361946186458562560000) :
    128 ≤ padicValNat 2 n ∧ padicValNat 2 n%4=2 ∧ ¬3 ∣ padicValNat 2 n ∧ ¬5 ∣ padicValNat 2 n := by
  have no := fun hm => other (wall_for_three_or_five_or_small h hs he hm)
  exact ⟨Nat.le_of_not_gt (fun ht => no (Or.inl ht)), necessary_residue h hs he,
    fun ht => no (Or.inr (Or.inl ht)), fun ht => no (Or.inr (Or.inr ht))⟩

/-- Each hypothetical second example has binary exponent at least 2038, and
each of its odd prime divisors is at least 1019 and is one or three modulo eight. -/
theorem large_odd_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (other : n ≠ 146361946186458562560000) :
    2038 ≤ padicValNat 2 n ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
       1019 ≤ q ∧ (q%8=1 ∨ q%8=3) := by
  obtain ⟨hm,h4,h3,h5⟩ := remaining_exponents h hs he other
  refine ⟨Interval.lower_bound h hs he hm h4 h3 h5, ?_⟩
  intro q qp q2 qd
  have q3 : q≠3 := fun eq => h3 (eq ▸ qd)
  have q5 : q≠5 := fun eq => h5 (eq ▸ qd)
  have q7 := Interval.smallPrime qp q2 q3 q5
  have qlarge : 1013 < q := by
    by_contra! small
    exact Interval.through_1013 h hs he hm h4 q qp q7 small qd
  refine ⟨Interval.nextPrime qp qlarge, ?_⟩
  rcases UnitaryResidues.prime_divisor_classes h hs h4 qp qd with a|b|a|b
  · exact (q2 a).elim
  · exact (q5 b).elim
  · exact Or.inl a
  · exact Or.inr b

#print axioms large_odd_divisors
#print axioms wall_for_three_or_five_or_small
#print axioms remaining_exponents
end UnitaryFourthFree
