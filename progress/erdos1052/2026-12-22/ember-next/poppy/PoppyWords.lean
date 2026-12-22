import PoppyStrip

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def poppySamples (n : ℕ) :=
  ((range 5) ×ˢ edelAll (n+4)).image fun c => (c.2/2^c.1)%2^n

theorem poppy_sample (H : EdelPath p) (n i : ℕ) : (p-1)/2^i%2^n∈poppySamples n := by
  obtain ⟨y,l,path,le,eq⟩ := poppy_strip H i
  refine mem_image.mpr ⟨(l,(y-1)%2^(n+4)),
    mem_product.mpr ⟨mem_range.mpr (by omega),edel_all_mem path _⟩,?_⟩
  dsimp only
  rw [eq]
  have cut (t : ℕ) : (t%2^(l+n))/2^l=t/2^l%2^n := by
    have pos : 0<2^l := by positivity
    rw [pow_add,Nat.mod_mul,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ pos),zero_add]
  rw [←cut,←cut (y-1),Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show l+n≤n+4 by omega))]

noncomputable def poppyWords := poppyBlocks (poppyBlocks poppySamples)

theorem poppy_samples (m : ℕ) : 13^m*(poppySamples m).card≤2^22*16^m := by
  have bd : (poppySamples m).card≤5*(edelAll (m+4)).card := by
    unfold poppySamples
    apply card_image_le.trans
    rw [card_product,card_range]
  have cap := Nat.mul_le_mul_left 5 (edel_all_count (m+4))
  rw [mul_left_comm 5,pow_add,pow_add] at cap
  have step : 5*265707*16^4≤2^22*(13:ℕ)^4 := by decide
  apply (Nat.mul_le_mul_left _ bd).trans
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(13:ℕ)^4)
  calc
    _ = 13^m*13^4*(5*(edelAll (m+4)).card) := by ring
    _ ≤ _ := cap
    _ = (5*265707*16^4)*16^m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ step
    _ = _ := by ring

theorem poppy_words (t : ℕ) : 13^t*(poppyWords t).card≤2^28*16^t :=
  poppy_total _ (8*2^22) (poppy_total _ (2^22) poppy_samples) t

#print axioms poppy_sample
#print axioms poppy_samples
#print axioms poppy_words

end FiveSeedForest
