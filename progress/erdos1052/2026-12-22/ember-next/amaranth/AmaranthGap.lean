import AmaranthWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def AmaranthSmall (e w : ℕ) : Prop :=
  e.Prime ∧ ∃ d, PoppyBad e d ∧ e ≤ 2*bayWidth d+Nat.log 2 e+2*w ∧
    e+4-4*bayHeight d+w ≤ Nat.log 2 e+4

noncomputable def amaranthSlice (E D N : ℕ) :=
  (range N).filter fun i => AmaranthSmall (E+D*i) (Nat.log 2 N)

theorem amaranth_gap_sub (E D N : ℕ) :
    amaranthSlice E D N ⊆ zelkSlice E D (amaranthA N) N := by
  intro i hi
  obtain ⟨lt,ep,d,fail,near,height⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨lt,ep,d,fail,?_⟩
  unfold zelkR amaranthA
  constructor <;> omega

theorem amaranth_gap :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ E D N : ℕ, 0 < D → 0 < N →
      (amaranthSlice E D N).card^864 ≤ C*N^847 := by
  obtain ⟨C,cp,bound⟩ := amaranth_progression
  refine ⟨C,cp,?_⟩
  intro E D N pos np
  apply (Nat.pow_le_pow_left (card_le_card (amaranth_gap_sub E D N)) _).trans
  exact bound E D _ N pos np (by unfold amaranthA;omega)

theorem amaranth_gap_uniform (R : ℕ) :
    ∃ N₀ : ℕ, ∀ E D N : ℕ, 0 < D → N₀ < N → R*(amaranthSlice E D N).card < N := by
  obtain ⟨N₀,bound⟩ := amaranth_uniform R
  refine ⟨N₀,?_⟩
  intro E D N pos large
  apply (Nat.mul_le_mul_left R (card_le_card (amaranth_gap_sub E D N))).trans_lt
  exact bound E D _ N pos large (by unfold amaranthA;omega)

#print axioms amaranth_gap_sub
#print axioms amaranth_gap
#print axioms amaranth_gap_uniform

end FiveSeedForest
