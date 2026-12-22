import AmaranthDyadic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem amaranth_progression :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ E D A N : ℕ, 0 < D → 0 < N → 2*A ≤ 5*(Nat.log 2 N+1) →
      (zelkSlice E D A N).card^864 ≤ C*N^847 := by
  obtain ⟨B,bp,bound⟩ := amaranth_dyadic
  refine ⟨B*2^847,bp.trans (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
  intro E D A N pos np wide
  let w := Nat.log 2 N+1
  have sub : zelkSlice E D A N ⊆ zelkSlice E D A (2^w) := by
    intro i hi
    obtain ⟨lt,bad⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp lt).trans
      (Nat.lt_pow_succ_log_self (by decide) N)),bad⟩
  have le : 2^w ≤ 2*N := by
    unfold w
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 np.ne')
  apply (Nat.pow_le_pow_left (card_le_card sub) 864).trans
  apply (bound E D A w pos (by unfold w; omega)).trans
  rw [mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

theorem amaranth_uniform (R : ℕ) :
    ∃ N₀ : ℕ, ∀ E D A N : ℕ, 0 < D → N₀ < N → 2*A ≤ 5*(Nat.log 2 N+1) →
      R*(zelkSlice E D A N).card < N := by
  obtain ⟨C,_,bound⟩ := amaranth_progression
  refine ⟨R^864*C,?_⟩
  intro E D A N pos large wide
  have np : 0 < N := by omega
  have step : R^864*C < N^17 := large.trans_le (Nat.le_self_pow (by decide) N)
  apply (Nat.pow_lt_pow_iff_left (by decide : (864:ℕ) ≠ 0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (bound E D A N pos np wide)).trans_lt
  rw [←mul_assoc,show N^864=N^17*N^847 by rw [←pow_add]]
  exact Nat.mul_lt_mul_of_pos_right step (by positivity)

#print axioms amaranth_progression
#print axioms amaranth_uniform

end FiveSeedForest
