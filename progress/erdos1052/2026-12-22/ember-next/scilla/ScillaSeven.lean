import RhubarbBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem scilla_cycle (k : ℕ) : 2^k ≡ 2^(k%3) [MOD 7] := by
  have h := (show 2^3 ≡ 1 [MOD 7] by decide).pow (k/3)
  rw [←pow_mul,one_pow] at h
  have r := h.mul_right (2^(k%3))
  rwa [←pow_add,one_mul,Nat.div_add_mod] at r

theorem scilla_seven (x u : ℕ) : (2^u*x^2+1)%7≠0 ∧ (x^2+2^u)%7≠0 := by
  have table : ∀ i∈List.range 7, ∀ j∈List.range 3,
      (2^j*i^2+1)%7≠0 ∧ (i^2+2^j)%7≠0 := by decide +kernel
  have md : x ≡ x%7 [MOD 7] := by rw [Nat.ModEq,Nat.mod_mod]
  have h := scilla_cycle u
  have p := (h.mul (md.pow 2)).add_right 1
  have r := (md.pow 2).add h
  unfold Nat.ModEq at p r
  rw [p,r]
  exact table _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))

theorem scilla_nonzero (h : (d*q)%7≠0) : q%7≠0 := by
  intro eq
  rw [Nat.mul_mod,eq,mul_zero] at h
  exact h rfl

#print axioms scilla_cycle
#print axioms scilla_seven
#print axioms scilla_nonzero

end FiveSeedForest
