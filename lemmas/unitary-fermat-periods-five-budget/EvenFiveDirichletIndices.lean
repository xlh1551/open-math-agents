import EvenFiveRoughIndices
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace EvenFiveSource

/-- Arbitrarily large indices escape any finite list of proper divisors,
yet their Mersenne numbers have prime factors equal to five modulo six. -/
theorem unbounded_rough_mersenne_obstructions (B N : ℕ) :
    ∃ r>N, (∀ d : ℕ, 2≤d → d≤B → ¬d∣r) ∧
      ∃ p : ℕ, p.Prime ∧ p%6=5 ∧ p∣2^r-1 :=
  rough_obstructions_of_primes_in_progressions Nat.forall_exists_prime_gt_and_modEq B N

theorem unbounded_rough_excluded_indices (B N : ℕ) :
    ∃ r>N, (∀ d : ℕ, 2≤d → d≤B → ¬d∣r) ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) →
        4∣padicValNat 2 n → (padicValNat 2 n).factorization 2=r → ¬(2^(2^r)+1).Prime := by
  obtain ⟨r,gt,rough,p,_,res,dv⟩ := unbounded_rough_mersenne_obstructions B N
  refine ⟨r,gt,rough,?_⟩
  intro n h hs four same fp
  subst r
  have one := mersenne_divisors h hs four fp dv
  omega

#print axioms unbounded_rough_mersenne_obstructions
#print axioms unbounded_rough_excluded_indices
end EvenFiveSource
