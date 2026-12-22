import BerberisZero

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem berberis_block (G : Finset ℕ) (high : 252≤s)
    (small : (48*k)^2*2^26*G.card ≤ s) :
    48*k*(s+1)*(asterSet 1 (2^(s+1)) G).card ≤ 2^(s+1) := by
  have le := berberis_cumulative G (N:=2^(s+1))
    (by rw [Nat.log_pow (by decide : 1<2)]; omega)
  rw [Nat.log_pow (by decide : 1<2)] at le
  let P := (asterSet 1 (2^(s+1)) G).card
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0<s+1 by omega)
  calc
    _ = (48*k)^2*((s+1)^3*P^2) := by unfold P; ring
    _ ≤ (48*k)^2*(2^26*(2^(s+1))^2*G.card) := Nat.mul_le_mul_left _ le
    _ = ((48*k)^2*2^26*G.card)*(2^(s+1))^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem berberis_geometric (t : ℕ) :
    (∑s∈Icc (t/2) t,(2:ℕ)^(s+1)) ≤ 4*2^t := by
  have h (n : ℕ) : (∑s∈range n,(2:ℕ)^(s+1))+2=2^(n+1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [sum_range_succ,pow_succ _ (n+1)]
      omega
  have sub : Icc (t/2) t ⊆ range (t+1) := fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
  have aux := h (t+1)
  rw [pow_succ _ (t+1),pow_succ _ t] at aux
  omega

theorem berberis_first (high : 252≤t/2) (large : k≤t/2) :
    6*k*t*2^(t/2) ≤ 2^t := by
  have le : 6*k*t ≤ 2^(t/2) := by
    apply le_trans _ (zamia_growth (r:=t/2) (by omega))
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 6 large) (by omega : t ≤ 2*(t/2+1))).trans
    nlinarith
  apply (Nat.mul_le_mul_right _ le).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms berberis_block
#print axioms berberis_geometric
#print axioms berberis_first

end FiveSeedForest
