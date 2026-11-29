import EvenFiveDirichletIndices
import FermatMinimalPeriods
namespace FermatMinimalPeriods

theorem primitive_periods (B : ℕ) :
    ∃ d>max B 1, (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧ obstruction d ∧
      (∀ t : ℕ, t∣d → t<d → ¬obstruction t) ∧
      (∀ p : ℕ, p.Prime → p%6=5 → p∣2^d-1 → orderOf (2:ZMod p)=d) :=
  minimal_of_progressions Nat.forall_exists_prime_gt_and_modEq B

theorem no_finite_divisor_test (S : Finset ℕ) :
    ¬∀ r : ℕ, obstruction r ↔ ∃ d∈S, d∣r := by
  intro test
  obtain ⟨d,big,rough,bad,_⟩ := primitive_periods (S.sup id)
  obtain ⟨s,mem,sd⟩ := (test d).mp bad
  have nonzero : s≠0 := by rintro rfl; simp at sd; omega
  have nonone : s≠1 := by
    rintro rfl
    obtain ⟨p,hp,_,divis⟩ := (test 1).mpr ⟨1,mem,dvd_refl _⟩
    exact hp.not_dvd_one divis
  exact rough s (by omega) (Finset.le_sup (f:=id) mem) sd

/-- For every progression of exponent indices an entire subprogression
is excluded by the same prime. Its exact order d is a divisibility-minimal
obstruction and all prime factors of d can exceed any prescribed bound. -/
theorem every_progression (M a B : ℕ) (hm : 0<M) :
    ∃ d>max B 1, M.Coprime d ∧ (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧
      (∀ t : ℕ, t∣d → t<d → ¬obstruction t) ∧
      ∃ p x : ℕ, p.Prime ∧ p%6=5 ∧ orderOf (2:ZMod p)=d ∧
        ∀ j : ℕ, x+M*d*j ≡ a [MOD M] ∧ p∣2^(x+M*d*j)-1 :=
  subprogression_of_minimal_periods primitive_periods M a B hm

#print axioms primitive_periods
#print axioms no_finite_divisor_test
#print axioms every_progression
end FermatMinimalPeriods
