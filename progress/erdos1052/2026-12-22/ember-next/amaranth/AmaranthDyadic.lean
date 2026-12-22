import AmaranthFactors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem amaranth_raw (frac : 40^h ≤ 33^h*2^c) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ E D A w : ℕ, 0 < D → 2*A ≤ 5*w →
      (zelkSlice E D A (2^w)).card^h ≤ B*2^(w+(w+2*A+2)+c*(w+A+4)) := by
  obtain ⟨C,cp,bound⟩ := amaranth_constant h
  refine ⟨2^(52*h)*(3^h*2^((2*h+4)*(2*h)))*C,?_,?_⟩
  · have : 0 < C := cp
    change 0 < _
    positivity
  intro E D A w pos wide
  obtain ⟨T,tp,size,limit⟩ := amaranth_maximum bound w A
  exact amaranth_combine (amaranth_power (zelk_count pos E tp limit) frac) wide size

theorem amaranth_dyadic :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ E D A w : ℕ, 0 < D → 2*A ≤ 5*w →
      (zelkSlice E D A (2^w)).card^864 ≤ B*(2^w)^847 := by
  obtain ⟨B,bp,bound⟩ := amaranth_raw (h:=864) (c:=240) (by decide +kernel)
  refine ⟨B*2^962,bp.trans (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
  intro E D A w pos wide
  apply (bound E D A w pos wide).trans
  rw [mul_assoc,←pow_mul,←pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms amaranth_raw
#print axioms amaranth_dyadic

end FiveSeedForest
