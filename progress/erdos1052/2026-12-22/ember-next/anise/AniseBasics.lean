import ZephyrCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def aniseHarmonic (X : ℕ) : ℚ := ∑ n∈Icc 1 X,(1:ℚ)/n

def aniseSquare (X : ℕ) : ℚ := ∑ n∈Icc 1 X,(1:ℚ)/(n:ℚ)^2

noncomputable def aniseSigma (R : ℕ) : ℚ := ∑ m∈R.divisors,(1:ℚ)/m

noncomputable def aniseFree (X g : ℕ) : ℚ := ∑ a∈zephyrDivisors X g,(1:ℚ)/a

theorem anise_cover {α β : Type} [DecidableEq β] (U : Finset β) (V : Finset α)
    (f : α → β) (w : β → ℚ) (nn : ∀b, 0≤w b) (sub : U⊆V.image f) :
    ∑ b∈U,w b ≤ ∑ a∈V,w (f a) :=
  (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => nn b)).trans
    (sum_image_le_of_nonneg (fun b _ => nn b))

theorem anise_sigma_nonneg (R : ℕ) : 0≤aniseSigma R :=
  sum_nonneg fun _ _ => by positivity

theorem anise_free_nonneg (X g : ℕ) : 0≤aniseFree X g :=
  sum_nonneg fun _ _ => by positivity

theorem anise_square_nonneg (X : ℕ) : 0≤aniseSquare X :=
  sum_nonneg fun _ _ => by positivity

#print axioms anise_cover
#print axioms anise_sigma_nonneg
#print axioms anise_free_nonneg
#print axioms anise_square_nonneg

end FiveSeedForest
