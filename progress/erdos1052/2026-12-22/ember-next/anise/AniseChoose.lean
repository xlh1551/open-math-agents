import AniseCount
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def anisePi (N : ℕ) : ℕ := Nat.count Nat.Prime (N+1)

theorem anise_pi_pos (hi : 2≤N) : 0<anisePi N := by
  unfold anisePi
  rw [Nat.count_eq_card_filter_range]
  exact card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩

theorem anise_choose (pos : 0<N) (hk : k≤N) :
    N.choose k ≤ N^anisePi N := by
  let P := (range (N+1)).filter Nat.Prime
  have eq : (∏ p∈P,p^(N.choose k).factorization p) = N.choose k := by
    refine Eq.trans (prod_filter_of_ne ?_) (Nat.prod_pow_factorization_choose N k hk)
    intro p _ h
    by_contra np
    exact h (by rw [Nat.factorization_eq_zero_of_not_prime _ np,pow_zero])
  have card : anisePi N=P.card := Nat.count_eq_card_filter_range _ _
  calc
    _ = ∏ p∈P,p^(N.choose k).factorization p := eq.symm
    _ ≤ ∏ _p∈P,N := prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le pos
    _ = _ := by rw [prod_const,card]

theorem anise_binomial (pos : 0<N) : 2^N ≤ (N+1)*N^anisePi N := by
  rw [←Nat.sum_range_choose]
  calc
    _ ≤ ∑ _k∈range (N+1),N^anisePi N :=
      sum_le_sum fun _ hk => anise_choose pos (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

#print axioms anise_pi_pos
#print axioms anise_choose
#print axioms anise_binomial

end FiveSeedForest
