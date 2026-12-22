import ZephyrPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def zephyrMass (b : ℕ) : ℚ := (2:ℚ)^b.primeFactors.card/b

theorem zephyr_pair_bound (hb : Squarefree b) (hc : Squarefree c)
    (sb : b≤D) (sc : c≤D) (gb : ZephyrValid g b.primeFactors)
    (gc : ZephyrValid g c.primeFactors) (N : ℕ) :
    ∑ x∈range N, zephyrForm b.primeFactors g (x+1)*zephyrForm c.primeFactors g (x+1) ≤
      (if b=c then (N:ℚ)*zephyrMass b else 0)+(D:ℚ)^2 := by
  have bp : b≠0 := hb.ne_zero
  have cp : c≠0 := hc.ne_zero
  have h := zephyr_correlation gb gc N
  dsimp only at h
  apply h.trans
  apply add_le_add
  · by_cases eq : b=c
    · subst c
      rw [if_pos rfl,if_pos rfl,union_idempotent,Nat.prod_primeFactors_of_squarefree hb]
      exact le_rfl
    have diff : b.primeFactors≠c.primeFactors := by
      intro e
      apply eq
      rw [←Nat.prod_primeFactors_of_squarefree hb,←Nat.prod_primeFactors_of_squarefree hc,e]
    rw [if_neg diff,if_neg eq,mul_zero]
  · rw [←Nat.primeFactors_mul bp cp]
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero bp cp)) (Nat.prod_primeFactors_dvd (b*c))
    rw [pow_two]
    exact_mod_cast le.trans (Nat.mul_le_mul sb sc)

#print axioms zephyr_pair_bound

end FiveSeedForest
