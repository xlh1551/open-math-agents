import AmaranthProgression

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def amaranthA (N : ℕ) : ℕ := 5*(Nat.log 2 N+1)/2

theorem amaranth_width_sub (wide : 3*b ≤ 5*Nat.log 2 N+6) (E D : ℕ) :
    ylangSlice E D b N ⊆ zelkSlice E D (amaranthA N) N := by
  intro i hi
  obtain ⟨lt,ep,d,fail,near⟩ := mem_filter.mp hi
  obtain ⟨_,_,large,_,low,_⟩ := quill_facts fail
  have big := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^16 ≤ E+D*i from large)
  refine mem_filter.mpr ⟨lt,ep,d,fail,?_⟩
  unfold zelkR amaranthA
  constructor <;> omega

theorem amaranth_width :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ E D b N : ℕ, 0 < D → 0 < N → 3*b ≤ 5*Nat.log 2 N+6 →
      (ylangSlice E D b N).card^864 ≤ C*N^847 := by
  obtain ⟨C,cp,bound⟩ := amaranth_progression
  refine ⟨C,cp,?_⟩
  intro E D b N pos np wide
  apply (Nat.pow_le_pow_left (card_le_card (amaranth_width_sub wide E D)) _).trans
  exact bound E D _ N pos np (by unfold amaranthA;omega)

theorem amaranth_width_uniform (R : ℕ) :
    ∃ N₀ : ℕ, ∀ E D b N : ℕ, 0 < D → N₀ < N → 3*b ≤ 5*Nat.log 2 N+6 →
      R*(ylangSlice E D b N).card < N := by
  obtain ⟨N₀,bound⟩ := amaranth_uniform R
  refine ⟨N₀,?_⟩
  intro E D b N pos large wide
  apply (Nat.mul_le_mul_left R (card_le_card (amaranth_width_sub wide E D))).trans_lt
  exact bound E D _ N pos large (by unfold amaranthA;omega)

#print axioms amaranth_width_sub
#print axioms amaranth_width
#print axioms amaranth_width_uniform

end FiveSeedForest
