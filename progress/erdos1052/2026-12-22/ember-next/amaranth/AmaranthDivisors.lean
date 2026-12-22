import AmaranthGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem amaranth_divisors (h : ℕ) (pos : 0 < M) :
    M.divisors.card^h ≤ (2^((h+4)*h))^(2^h)*M := by
  let C := 2^((h+4)*h)
  let S := M.primeFactors.filter fun p => p < 2^h
  have sub : S ⊆ range (2^h) := fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have small : S.card ≤ 2^h := (card_le_card sub).trans (card_range _).le
  have cp : 0 < C := by unfold C; positivity
  rw [Nat.card_divisors pos.ne',←prod_pow]
  calc
    _ ≤ ∏ p ∈ M.primeFactors, ((if p < 2^h then C else 1)*p^M.factorization p) :=
      prod_le_prod' (fun p hp => amaranth_local h _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = C^S.card*M := by
      rw [prod_mul_distrib,←prod_filter,prod_const,←Nat.prod_primeFactors_pow_factorization pos.ne']
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right cp small)

theorem amaranth_constant (h : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ, 0 < M → M.divisors.card^h ≤ C*M :=
  ⟨(2^((h+4)*h))^(2^h),by change 0 < _; positivity,fun _ hp => amaranth_divisors h hp⟩

#print axioms amaranth_divisors
#print axioms amaranth_constant

end FiveSeedForest
