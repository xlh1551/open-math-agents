import AsterSet

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aster_sum_bound {Z : ℕ} {G : Finset ℕ} (sub : ∀g∈G,g≤Z) :
    asterSum G ≤ 96*Z := by
  have inc : asterGaps G ⊆ zephyrGaps Z := by
    intro g hg
    obtain ⟨mem,lo,odd⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,sub g mem⟩,odd⟩
  exact (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => sq_nonneg _)).trans (anise_gaps Z)

theorem aster_factor {Z : ℕ} {G : Finset ℕ} (sub : ∀g∈G,g≤Z) (zp : 0<Z)
    (le : (t:ℚ)^2*x ≤ N*(1+64*asterSum G)) : t^2*x ≤ 6145*N*Z := by
  have p : (1:ℚ)≤Z := by exact_mod_cast zp
  have cmp : 1+64*asterSum G ≤ 6145*Z := by linarith [aster_sum_bound sub]
  have up := le.trans (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg N))
  rw [mul_left_comm (N:ℚ),←mul_assoc] at up
  exact_mod_cast up

theorem aster_initial {Z : ℕ} (E : ℕ) {G : Finset ℕ} (sub : ∀g∈G,g≤Z) (zp : 0<Z)
    (low : 2^t≤N) : t^2*(asterSet E N G).card ≤ 6145*N*Z := by
  by_cases high : 252≤t
  · exact aster_factor sub zp (aster_arbitrary E G high low)
  have inc : asterSet E N G ⊆ zamiaInterval E N := by
    intro e he
    obtain ⟨mem,_,_,d,bad,_⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem,d,bad⟩
  have le := (Nat.mul_le_mul (Nat.le_log_of_pow_le (by decide : 1<2) low)
    (card_le_card inc)).trans (zamia_uniform E N)
  rw [pow_two,mul_assoc]
  apply (Nat.mul_le_mul (by omega : t≤252) le).trans
  exact (show 252*(14*N) ≤ 6145*N by omega).trans (Nat.le_mul_of_pos_right _ zp)

#print axioms aster_sum_bound
#print axioms aster_factor
#print axioms aster_initial

end FiveSeedForest
